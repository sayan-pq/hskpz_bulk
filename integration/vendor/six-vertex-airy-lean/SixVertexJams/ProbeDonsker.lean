import AHPortCompat
import SixVertexJams.ProbeApproximationGeometry
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The functional central limit theorem for the probe walk

On each dyadic mesh, the coarse interpolations converge in law to the
corresponding interpolated normal increments. A union over block-window
maxima bounds the error between the full and coarse paths.
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory ProbabilityTheory Brownian
open scoped Topology BigOperators ENNReal

noncomputable section

theorem probabilityMeasure_levyProkhorovDist_map_le {Ω S : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f g : Ω → S} (hf : Measurable f) (hg : Measurable g)
    {δ : ℝ} (hδ : 0 ≤ δ) (hCouple : μ {ω | δ < dist (f ω) (g ω)} ≤ ENNReal.ofReal δ) :
    levyProkhorovDist (μ.map f) (μ.map g) ≤ δ := by
  letI : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  letI : IsProbabilityMeasure (μ.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  apply levyProkhorovDist_le_of_forall_le _ _ hδ
  intro ε B hε hB
  rw [Measure.map_apply hf hB, Measure.map_apply hg Metric.isOpen_thickening.measurableSet]
  have hSubset : f ⁻¹' B ⊆ g ⁻¹' Metric.thickening ε B ∪ {ω | δ < dist (f ω) (g ω)} := by
    intro ω hω
    by_cases h : δ < dist (f ω) (g ω)
    · exact Or.inr h
    · refine Or.inl (Metric.mem_thickening_iff.mpr ⟨f ω, hω, ?_⟩)
      rw [dist_comm]
      exact (le_of_not_gt h).trans_lt hε
  exact (measure_mono hSubset).trans ((measure_union_le _ _).trans
    (add_le_add_right (hCouple.trans (ENNReal.ofReal_le_ofReal hε.le)) _))

private theorem probeProductMeasure_map_window (W : Weights) {lam : ℝ} (hlam : 0 < lam)
    {n a l : ℕ} (h : a + l ≤ n) :
    (probeProductMeasure W hlam n).map (probeWindow h) = probeProductMeasure W hlam l := by
  let g (i : Fin l) : Fin n := ⟨a + i.val, (Nat.add_lt_add_left i.isLt _).trans_le h⟩
  have hg : Function.Injective g := by
    intro i j he
    have H : a + i.val = a + j.val := congrArg Fin.val he
    exact Fin.ext (Nat.add_left_cancel H)
  exact probeProductMeasure_map_coordinates W hlam g hg

private theorem blockWindowLength_le {M n : ℕ} (hM : 0 < M) (hn : M * (M + 1) ≤ n) (i : Fin M) :
    (approximationWindowLength M n i : ℝ) ≤ 2 * (n : ℝ) / (M : ℝ) := by
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hq : ((n / M : ℕ) : ℝ) ≤ (n : ℝ) / M :=
    (le_div_iff₀ hMr).mpr (by exact_mod_cast Nat.div_mul_le_self n M)
  have hn' : (M : ℝ) + 1 ≤ (n : ℝ) / M := by
    apply (le_div_iff₀ hMr).mpr
    rw [mul_comm]
    exact_mod_cast hn
  have hW : approximationWindowLength M n i ≤ n / M + M + 1 := min_le_left _ _
  have hCast : (approximationWindowLength M n i : ℝ) ≤ ((n / M : ℕ) : ℝ) + M + 1 := by exact_mod_cast hW
  rw [mul_div_assoc, two_mul]
  linarith only [hq, hn', hCast]

theorem tendsto_probeScale_atTop (W : Weights) {K : Set ℝ} (hK : IsCompact K) (hPos : K ⊆ Ioi 0)
    (lam : ℕ → ℝ) (n : ℕ → ℕ) (hLam : ∀ᶠ j in atTop, lam j ∈ K) (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => probeBlockScale W (lam j) (n j)) atTop atTop := by
  obtain ⟨m, hm, M, hM, hB⟩ := exists_variance_bounds W hK hPos
  have hs := (tendsto_sqrt_nat_atTop.comp hn).const_mul_atTop (Real.sqrt_pos.mpr hm)
  apply tendsto_atTop_mono' _ ?_ hs
  filter_upwards [hLam] with j hj
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hB _ hj).1) (Real.sqrt_nonneg _)

private theorem eventual_probeApprox_error (W : Weights) {K : Set ℝ} (hK : IsCompact K) (hPos : K ⊆ Ioi 0)
    (lam : ℕ → ℝ) (n : ℕ → ℕ) (hlam : ∀ j, 0 < lam j) (hLam : ∀ᶠ j in atTop, lam j ∈ K)
    (hn : Tendsto n atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b > 0, ∀ M : ℕ, 0 < M → ∀ᶠ j in atTop,
      (probeProductMeasure W (hlam j) (n j)).real
        {x | δ < dist (scaledProbePath W (lam j) x) (coarseProbePath W (lam j) M x)} ≤
          2 * (M : ℝ) * Real.exp (-b * (M : ℝ)) := by
  obtain ⟨m, hm, _, _, hV⟩ := exists_variance_bounds W hK hPos
  obtain ⟨c, hc, hTail⟩ := exists_productMeasure_chordDeviation_tail W hK hPos
  let a := δ ^ 2 * m / 8
  let b := c * a
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨b, mul_pos hc ha, ?_⟩
  intro M hM
  have hU := ((tendsto_probeScale_atTop W hK hPos lam n hLam hn).const_mul_atTop (half_pos hδ)).eventually_ge_atTop
    (a * (M : ℝ))
  filter_upwards [hLam, hn.eventually_ge_atTop (M * (M + 1)), hU] with j hj hjN hjU
  let N := n j
  let l := lam j
  let ρ := probeBlockScale W l N
  let U := δ * ρ / 2
  let ν := rowVariance ((W.c / W.b) ^ 2) l
  let μ := probeProductMeasure W (hlam j) N
  have hNM : M ≤ N := (by nlinarith : M ≤ M * (M + 1)).trans hjN
  have hn₀ : 0 < N := hM.trans_le hNM
  have hν : m ≤ ν := (hV l hj).1
  have hρ : 0 < ρ := mul_pos (Real.sqrt_pos.mpr (hm.trans_le hν)) (Real.sqrt_pos.mpr (by exact_mod_cast hn₀))
  have hu : 0 < U := div_pos (mul_pos hδ hρ) (by norm_num)
  have hU' : a * (M : ℝ) ≤ U := by
    change a * (M : ℝ) ≤ (δ / 2) * ρ at hjU
    simpa only [U, mul_div_right_comm] using hjU
  let A (i : Fin M) : Set (Fin N → ℕ) :=
    (probeWindow (approximationWindow_fits M N i)) ⁻¹' chordDeviationEvent (approximationWindowLength M N i) (stepMean W l) U
  have hEach (i : Fin M) : μ.real (A i) ≤ 2 * Real.exp (-b * (M : ℝ)) := by
    let L := approximationWindowLength M N i
    have hL : 0 < L := (Nat.div_pos hNM hM).trans_le (completeBlock_le_approximationWindow M N i)
    have hLR : 0 < (L : ℝ) := by exact_mod_cast hL
    have hEach := hTail l hj hL U hu.le
    have hMap : μ.real (A i) = (probeProductMeasure W (hlam j) L).real (chordDeviationEvent L (stepMean W l) U) := by
      change μ.real ((probeWindow (approximationWindow_fits M N i)) ⁻¹' chordDeviationEvent L (stepMean W l) U) = _
      rw [← map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete,
        probeProductMeasure_map_window W (hlam j)]
    have hLen : (L : ℝ) ≤ 2 * (N : ℝ) / (M : ℝ) := blockWindowLength_le hM hjN i
    have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
    have hLen' : (L : ℝ) * M ≤ 2 * (N : ℝ) := (le_div_iff₀ hMr).mp hLen
    have hSq : ρ ^ 2 = ν * (N : ℝ) := by
      change (Real.sqrt ν * Real.sqrt (N : ℝ)) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt (hm.le.trans hν), Real.sq_sqrt (Nat.cast_nonneg N)]
    have hB : a * (M : ℝ) ≤ U ^ 2 / (L : ℝ) := by
      apply (le_div_iff₀ hLR).mpr
      have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
      have hA := mul_le_mul_of_nonneg_left hLen' (by positivity : 0 ≤ δ ^ 2 * m / 8)
      have hB' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hν hN) (sq_nonneg δ)
      dsimp only [U, a]
      nlinarith only [hA, hB', hSq, show (δ * ρ / 2) ^ 2 = δ ^ 2 * ρ ^ 2 / 4 by ring,
        congrArg (fun z : ℝ => δ ^ 2 * z) hSq]
    have hArg : -c * min (U ^ 2 / (L : ℝ)) U ≤ -b * (M : ℝ) := by
      have hM' := le_min hB hU'
      dsimp only [b]
      nlinarith only [mul_le_mul_of_nonneg_left hM' hc.le]
    rw [hMap]
    exact hEach.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hArg) (by norm_num))
  have hBad : {x | δ < dist (scaledProbePath W l x) (coarseProbePath W l M x)} ⊆ ⋃ i, A i := by
    intro x hx
    by_contra hx'
    have hWin (i : Fin M) (r : ℕ) (hr : r ≤ approximationWindowLength M N i) :
      |chordPrefix (stepMean W l) (probeWindow (approximationWindow_fits M N i) x) r| ≤ U := by
        exact le_of_not_gt fun h => hx' (mem_iUnion.mpr ⟨i, r, hr, h⟩)
    have hGeom := scaledProbePath_sub_coarse_le W (hlam j) hM hNM x hu.le hWin
    change δ < dist (scaledProbePath W l x) (coarseProbePath W l M x) at hx
    rw [dist_eq_norm] at hx
    have hD : 2 * U / ρ = δ := by unfold U; field_simp
    rw [hD] at hGeom
    exact hx.not_ge hGeom
  calc
    _ ≤ μ.real (⋃ i, A i) := measureReal_mono hBad
    _ ≤ ∑ i, μ.real (A i) := measureReal_iUnion_fintype_le A
    _ ≤ ∑ _ : Fin M, 2 * Real.exp (-b * (M : ℝ)) := Finset.sum_le_sum fun i _ => hEach i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

def brownianUnitLaw : ProbabilityMeasure UnitPath := ⟨brownianUnitMeasure, inferInstance⟩

private theorem tendsto_brownianApproxLaw : Tendsto brownianApproxLaw atTop (𝓝 brownianUnitLaw) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hm (m : ℕ) : (∫ p, f p ∂(brownianApproxLaw m).toMeasure) = ∫ ω, f (brownianApprox m ω) ∂normalProduct := by
    change (∫ p, f p ∂normalProduct.map (brownianApprox m)) = _
    rw [integral_map (measurable_brownianApprox m).aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have hB : (∫ p, f p ∂brownianUnitLaw.toMeasure) = ∫ ω, f (brownianUnitSample ω) ∂normalProduct := by
    change (∫ p, f p ∂normalProduct.map brownianUnitSample) = _
    rw [integral_map aemeasurable_brownianUnitSample f.continuous.measurable.aestronglyMeasurable]
  simp_rw [hm, hB]
  apply tendsto_integral_filter_of_norm_le_const
  · exact Eventually.of_forall fun m => (f.continuous.measurable.comp (measurable_brownianApprox m)).aestronglyMeasurable
  · exact ⟨‖f‖, Eventually.of_forall fun m => ae_of_all _ fun ω => f.norm_coe_le_norm (brownianApprox m ω)⟩
  · filter_upwards [ae_tendsto_brownianUnitSample] with ω hω
    exact f.continuous.continuousAt.tendsto.comp hω

/-- Donsker's theorem for the centered, variance-normalized probe walk, including varying
positive row tilts constrained to a compact set. -/
theorem tendsto_scaledProbePathLaw (W : Weights) {K : Set ℝ} (hK : IsCompact K) (hPos : K ⊆ Ioi 0)
    (lam : ℕ → ℝ) (n : ℕ → ℕ) (hlam : ∀ j, 0 < lam j)
    (hLam : ∀ᶠ j in atTop, lam j ∈ K) (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => scaledProbePathLaw W (hlam j) (n j)) atTop (𝓝 brownianUnitLaw) := by
  let E := LevyProkhorov.probabilityMeasureHomeomorph (Ω := UnitPath)
  suffices h : Tendsto (fun j => E (scaledProbePathLaw W (hlam j) (n j))) atTop (𝓝 (E brownianUnitLaw)) by
    have h' := (E.symm.continuous.continuousAt (x := E brownianUnitLaw)).tendsto.comp h
    simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using h'
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨b, hb, hApp⟩ := eventual_probeApprox_error W hK hPos lam n hlam hLam hn hδ
  have hMesh : Tendsto (fun m : ℕ => ((2 ^ m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2))
  have hExp : Tendsto (fun m : ℕ => 2 * ((2 ^ m : ℕ) : ℝ) * Real.exp (-b * ((2 ^ m : ℕ) : ℝ))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b hb).const_mul 2).comp hMesh
    simpa only [Function.comp_def, Real.rpow_one, mul_zero, mul_assoc] using h
  have hBrown := (E.continuous.continuousAt (x := brownianUnitLaw)).tendsto.comp tendsto_brownianApproxLaw
  obtain ⟨m, hmEx, hmBrown⟩ := ((hExp.eventually_lt_const hδ).and ((Metric.tendsto_nhds.mp hBrown) δ hδ)).exists
  let M := (2 ^ m : ℕ)
  have hM : 0 < M := by dsimp [M]; positivity
  have hCoarse := (E.continuous.continuousAt (x := brownianApproxLaw m)).tendsto.comp
    (tendsto_coarseProbeLaw W hK hPos lam n hlam hLam hn m)
  filter_upwards [hApp M hM, (Metric.tendsto_nhds.mp hCoarse) δ hδ] with j hjApp hjC
  have hjA : dist (E (scaledProbePathLaw W (hlam j) (n j)))
      (E (coarseProbeLaw W (hlam j) M (n j))) ≤ δ := by
    let μ := probeProductMeasure W (hlam j) (n j)
    let A : Set (Fin (n j) → ℕ) := {x | δ < dist (scaledProbePath W (lam j) x) (coarseProbePath W (lam j) M x)}
    have hProb : μ A ≤ ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
      exact ENNReal.ofReal_le_ofReal (hjApp.trans hmEx.le)
    exact probabilityMeasure_levyProkhorovDist_map_le μ (measurable_of_countable _)
      (measurable_of_countable _) hδ.le hProb
  have hDist := dist_triangle (E (scaledProbePathLaw W (hlam j) (n j)))
    (E (coarseProbeLaw W (hlam j) M (n j))) (E brownianUnitLaw)
  have hDC := dist_triangle (E (coarseProbeLaw W (hlam j) M (n j))) (E (brownianApproxLaw m)) (E brownianUnitLaw)
  change dist (E (coarseProbeLaw W (hlam j) M (n j))) (E (brownianApproxLaw m)) < δ at hjC
  change dist (E (brownianApproxLaw m)) (E brownianUnitLaw) < δ at hmBrown
  linarith only [hDist, hDC, hjA, hjC, hmBrown, show δ = ε / 4 from rfl, hε]

end

end SixVertexJams.Probe
