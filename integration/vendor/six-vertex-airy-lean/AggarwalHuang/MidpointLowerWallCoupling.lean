import AHPortCompat
import AggarwalHuang.MidpointGapInduction
import AggarwalHuang.QuantileCoupling

/-!
# Measurable lower wall gap couplings for Gaussian midpoints

This proves the induction in Lemma 5.12 when the upper wall is shared.
The scalar input is the two-sided height comparison for the bottom
midpoint. A canonical quantile coupling makes every induction step
measurable in the pair of lower walls.
-/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The two CDF inequalities for the bottom-rank height band in (5.9). -/
def HasBottomMidpointHeightBands : Prop :=
  ∀ {n : ℕ} (means : Fin (n+1) → ℝ), StrictAnti means →
    ∀ {variance : NNReal}, variance ≠ 0 →
    ∀ {lower lower' upper : ℝ}, lower' ≤ lower → lower < upper →
    let B := variableLowerWallBottomHeightKernel means variance upper
    (∀ r : ℝ, cdf (B lower) r ≤ cdf (B lower') r) ∧
    ∀ r : ℝ, cdf (B lower') r ≤ cdf (B lower) (r + (lower - lower'))

private def bottomHeightPairKernel {n : ℕ} (means : Fin (n+1) → ℝ)
    (variance : NNReal) (upper : ℝ) : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  let B := variableLowerWallBottomHeightKernel means variance upper
  quantileCouplingKernel (Kernel.comap B Prod.fst measurable_fst)
    (Kernel.comap B Prod.snd measurable_snd)

instance bottomHeightPairKernel_isMarkov {n : ℕ} (means : Fin (n+1) → ℝ)
    (variance : NNReal) (upper : ℝ) :
    IsMarkovKernel (bottomHeightPairKernel means variance upper) := by
  unfold bottomHeightPairKernel
  infer_instance

private theorem bottomHeightPairKernel_fst {n : ℕ} (means : Fin (n+1) → ℝ)
    (variance : NNReal) (upper : ℝ) (w : ℝ × ℝ) :
    (bottomHeightPairKernel means variance upper w).fst =
      variableLowerWallBottomHeightKernel means variance upper w.1 := by
  rw [bottomHeightPairKernel, quantileCouplingKernel_fst, Kernel.comap_apply]

private theorem bottomHeightPairKernel_snd {n : ℕ} (means : Fin (n+1) → ℝ)
    (variance : NNReal) (upper : ℝ) (w : ℝ × ℝ) :
    (bottomHeightPairKernel means variance upper w).snd =
      variableLowerWallBottomHeightKernel means variance upper w.2 := by
  rw [bottomHeightPairKernel, quantileCouplingKernel_snd, Kernel.comap_apply]

private theorem ae_bottomHeightPairKernel_band {n : ℕ} (hBand : HasBottomMidpointHeightBands)
    (means : Fin (n+1) → ℝ) (hMeans : StrictAnti means)
    {variance : NNReal} (hVariance : variance ≠ 0)
    {lower lower' upper : ℝ} (hOrder : lower' ≤ lower) (hWalls : lower < upper) :
    ∀ᵐ p ∂bottomHeightPairKernel means variance upper (lower, lower'),
      p.2 ≤ p.1 ∧ p.1 - lower ≤ p.2 - lower' := by
  obtain ⟨hCDF, hShift⟩ := hBand means hMeans hVariance hOrder hWalls
  let B := variableLowerWallBottomHeightKernel means variance upper
  let C : Kernel (ℝ × ℝ) ℝ := Kernel.comap B Prod.fst measurable_fst
  let D : Kernel (ℝ × ℝ) ℝ := Kernel.comap B Prod.snd measurable_snd
  let w := (lower, lower')
  let g (u : QuantileSeed) :=
    (distributionQuantile (C w) u, distributionQuantile (D w) u)
  have hMeas : Measurable g := by
    have hEmbedding : Measurable (fun u : QuantileSeed => (w, u)) :=
      measurable_const.prodMk measurable_id
    change Measurable ((fun z : (ℝ × ℝ) × QuantileSeed =>
      (distributionQuantile (C z.1) z.2, distributionQuantile (D z.1) z.2)) ∘
        fun u => (w, u))
    exact ((measurable_distributionQuantile C).prodMk
      (measurable_distributionQuantile D)).comp hEmbedding
  have hRel : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.1 - lower ≤ p.2 - lower'} :=
    (measurableSet_le measurable_snd measurable_fst).inter
      (measurableSet_le (measurable_fst.sub_const _) (measurable_snd.sub_const _))
  change ∀ᵐ p ∂quantileCouplingKernel C D w, _
  rw [quantileCouplingKernel_apply C D w]
  refine (ae_map_iff hMeas.aemeasurable hRel).mpr (ae_of_all _ fun u => ?_)
  change (g u).2 ≤ (g u).1 ∧ (g u).1 - lower ≤ (g u).2 - lower'
  have h := distributionQuantile_band (μ := B lower') (ν := B lower) hCDF hShift u
  exact ⟨h.1, by change distributionQuantile (B lower) u - lower ≤
    distributionQuantile (B lower') u - lower'; linarith only [h.2]⟩

private theorem ae_bottomHeightPairKernel_mem {n : ℕ} (means : Fin (n+1) → ℝ)
    {variance : NNReal} (hVariance : variance ≠ 0)
    {lower lower' upper : ℝ} (hL : lower < upper) (hR : lower' < upper) :
    ∀ᵐ p ∂bottomHeightPairKernel means variance upper (lower, lower'),
      p.1 ∈ Ioo lower upper ∧ p.2 ∈ Ioo lower' upper := by
  let π := bottomHeightPairKernel means variance upper (lower, lower')
  have hp : ∀ᵐ p ∂π, p.1 ∈ Ioo lower upper :=
    ae_of_ae_map measurable_fst.aemeasurable (by
      change ∀ᵐ x ∂π.fst, x ∈ Ioo lower upper
      rw [bottomHeightPairKernel_fst]
      exact ae_variableLowerWallBottomHeightKernel_mem means hVariance hL)
  have hq : ∀ᵐ p ∂π, p.2 ∈ Ioo lower' upper :=
    ae_of_ae_map measurable_snd.aemeasurable (by
      change ∀ᵐ x ∂π.snd, x ∈ Ioo lower' upper
      rw [bottomHeightPairKernel_snd]
      exact ae_variableLowerWallBottomHeightKernel_mem means hVariance hR)
  exact hp.and hq

private def repeatFinOne (p : ℝ × ℝ) : (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  (fun _ => p.1, fun _ => p.2)

private theorem measurable_repeatFinOne : Measurable repeatFinOne :=
  (Measurable.of_eval fun _ => measurable_fst).prodMk
    (Measurable.of_eval fun _ => measurable_snd)

private theorem measurable_repeatHeight : Measurable (fun x : ℝ => fun _ : Fin 1 => x) :=
  Measurable.of_eval fun _ => measurable_id

private theorem map_eval_last_fin_one (μ : Measure (Fin 1 → ℝ)) :
    (μ.map (fun z => z (Fin.last 0))).map (fun x (_ : Fin 1) => x) = μ := by
  rw [Measure.map_map measurable_repeatHeight
    (measurable_pi_apply (Fin.last 0))]
  have h : (fun x : ℝ => fun _ : Fin 1 => x) ∘ (fun z => z (Fin.last 0)) = id := by
    funext z i
    exact congrArg z (Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega))
  rw [h, Measure.map_id]

/-- Given the bottom height band, construct a measurable coupling kernel
that compares every adjacent gap for each pair of lower walls and a
shared upper wall. -/
theorem exists_midpointLowerWallCouplingKernel (hBand : HasBottomMidpointHeightBands)
    {n : ℕ} (means : Fin (n+1) → ℝ) (hMeans : StrictAnti means)
    {variance : NNReal} (hVariance : variance ≠ 0) (upper : ℝ) :
    ∃ κ : Kernel (ℝ × ℝ) ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)),
      IsMarkovKernel κ ∧ ∀ {lower lower' : ℝ}, lower' ≤ lower → lower < upper →
      (κ (lower, lower')).fst = orderedMidpointLaw means variance lower upper ∧
      (κ (lower, lower')).snd = orderedMidpointLaw means variance lower' upper ∧
      ∀ᵐ p ∂κ (lower, lower'), MidpointGapOrder lower upper lower' upper p.1 p.2 := by
  induction n with
  | zero =>
      let C := bottomHeightPairKernel means variance upper
      let κ := C.map repeatFinOne
      have hκ (w : ℝ × ℝ) : κ w = (C w).map repeatFinOne :=
        Kernel.map_apply C measurable_repeatFinOne w
      have hMarkov : IsMarkovKernel κ := ⟨fun w => by
        rw [hκ]
        exact Measure.isProbabilityMeasure_map measurable_repeatFinOne.aemeasurable⟩
      refine ⟨κ, hMarkov, ?_⟩
      intro lower lower' hOrder hWalls
      let w := (lower, lower')
      have hL : lower < upper := hWalls
      have hR := hOrder.trans_lt hWalls
      refine ⟨?_, ?_, ?_⟩
      · change (κ w).map Prod.fst = _
        rw [hκ, Measure.map_map measurable_fst measurable_repeatFinOne]
        change (C w).map ((fun x (_ : Fin 1) => x) ∘ Prod.fst) = _
        rw [← Measure.map_map measurable_repeatHeight measurable_fst]
        change (C w).fst.map _ = _
        rw [bottomHeightPairKernel_fst, variableLowerWallBottomHeightKernel, Kernel.map_apply _
          (measurable_pi_apply (Fin.last 0)), variableLowerWallMidpointKernel_apply means hVariance hL]
        exact map_eval_last_fin_one _
      · change (κ w).map Prod.snd = _
        rw [hκ, Measure.map_map measurable_snd measurable_repeatFinOne]
        change (C w).map ((fun x (_ : Fin 1) => x) ∘ Prod.snd) = _
        rw [← Measure.map_map measurable_repeatHeight measurable_snd]
        change (C w).snd.map _ = _
        rw [bottomHeightPairKernel_snd, variableLowerWallBottomHeightKernel, Kernel.map_apply _
          (measurable_pi_apply (Fin.last 0)), variableLowerWallMidpointKernel_apply means hVariance hR]
        exact map_eval_last_fin_one _
      · change ∀ᵐ _ ∂κ w, _
        rw [hκ]
        apply (ae_map_iff measurable_repeatFinOne.aemeasurable
          (measurableSet_midpointGapOrder lower upper lower' upper)).mpr
        filter_upwards [ae_bottomHeightPairKernel_band hBand means hMeans hVariance hOrder hWalls]
          with p hp
        exact ⟨hp.2, sub_le_sub_left hp.1 _, fun j => Fin.elim0 j⟩
  | succ n ih =>
      let meansTop (i : Fin (n+1)) := means i.castSucc
      have hMeansTop : StrictAnti meansTop :=
        fun _ _ h => hMeans (Fin.castSucc_lt_castSucc_iff.mpr h)
      obtain ⟨η, hη, hCompare⟩ := ih meansTop hMeansTop
      letI : IsMarkovKernel η := hη
      let C := bottomHeightPairKernel means variance upper
      let D : Kernel ((ℝ × ℝ) × (ℝ × ℝ)) _ :=
        Kernel.comap η Prod.snd measurable_snd
      let κ := (C ⊗ₖ D).map (midpointPairRebuild (n+1))
      have hκ (w : ℝ × ℝ) :
          κ w = (C w ⊗ₘ η).map (midpointPairRebuild (n+1)) := by
        change ((C ⊗ₖ D).map (midpointPairRebuild (n+1))) w = _
        rw [Kernel.map_apply _ (measurable_midpointPairRebuild _),
          Kernel.compProd_apply_eq_compProd_sectR]
        have hSect : D.sectR w = η := by
          ext p s hs
          rw [Kernel.sectR_apply]
          change (Kernel.comap η Prod.snd measurable_snd) (w, p) s = _
          rw [Kernel.comap_apply]
        rw [hSect]
      have hMarkov : IsMarkovKernel κ := ⟨fun w => by
        rw [hκ]
        exact Measure.isProbabilityMeasure_map (measurable_midpointPairRebuild _).aemeasurable⟩
      refine ⟨κ, hMarkov, ?_⟩
      intro lower lower' hOrder hWalls
      let w := (lower, lower')
      let π := C w
      have hWalls' := hOrder.trans_lt hWalls
      have hPL : π.fst =
          ((orderedMidpointLaw means variance lower upper).map (bottomMidpointSplit (n+1))).fst := by
        rw [bottomHeightPairKernel_fst, variableLowerWallBottomHeightKernel_apply means hVariance hWalls]
      have hPR : π.snd =
          ((orderedMidpointLaw means variance lower' upper).map (bottomMidpointSplit (n+1))).fst := by
        rw [bottomHeightPairKernel_snd, variableLowerWallBottomHeightKernel_apply means hVariance hWalls']
      have hBands := ae_bottomHeightPairKernel_band hBand means hMeans hVariance hOrder hWalls
      have hBounds := ae_bottomHeightPairKernel_mem means hVariance hWalls hWalls'
      have hUpper : ∀ᵐ p ∂π,
          (η p).fst = orderedMidpointBottomKernel meansTop variance lower upper p.1 ∧
          (η p).snd = orderedMidpointBottomKernel meansTop variance lower' upper p.2 ∧
          ∀ᵐ q ∂η p, MidpointGapOrder p.1 upper p.2 upper q.1 q.2 := by
        filter_upwards [hBands, hBounds] with p hp hq
        obtain ⟨hLeft, hRight, hGap⟩ := hCompare hp.1 hq.1.2
        rw [orderedMidpointBottomKernel_apply meansTop variance hq.1
              (independentMidpointLaw_orderedMidpointRegion_pos _ hVariance hq.1.2).ne',
            orderedMidpointBottomKernel_apply meansTop variance hq.2
              (independentMidpointLaw_orderedMidpointRegion_pos _ hVariance hq.2.2).ne']
        exact ⟨hLeft, hRight, hGap⟩
      change (κ w).fst = _ ∧ (κ w).snd = _ ∧ ∀ᵐ _ ∂κ w, _
      rw [hκ]
      exact midpoint_gap_coupling_of_bottom_couplings hPL hPR
        (hBands.mono fun _ hp => hp.2) (hUpper.mono fun _ hp => hp.1)
        (hUpper.mono fun _ hp => hp.2.1) (hUpper.mono fun _ hp => hp.2.2)

end

end AggarwalHuang
