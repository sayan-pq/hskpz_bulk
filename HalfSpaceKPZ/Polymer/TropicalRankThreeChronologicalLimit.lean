module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeChronologicalDriver
public import HalfSpaceKPZ.Polymer.CompactOpenDistribution

/-! # The Brownian limit for the chronological word driver -/

noncomputable section
public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private abbrev μ := (rankThreePoissonClockProductLaw : Measure (ℕ → RankThreeWord))

private theorem measure_rankThreeClockCell_tail (q : Fin 3 × ℕ) {z : ℝ} (hz : 2 ≤ z) :
    μ {ω | z ≤ (rankThreePoissonClockCell q ω:ℝ)} ≤ ENNReal.ofReal (64/z^4) := by
  let f (ω : ℕ → RankThreeWord) := ((rankThreePoissonClockCell q ω:ℝ)-1)^4
  let r := ENNReal.ofReal ((z/2)^4)
  have hr : r ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hrf : r ≠ ∞ := ENNReal.ofReal_ne_top
  have mf : Measurable f := (((Measurable.of_discrete : Measurable ((↑) : ℕ → ℝ)).comp
    (measurable_rankThreePoissonClockCell q)).sub_const 1).pow_const 4
  have hI : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = ENNReal.ofReal 4 := by
    let g (n : ℕ) := ((n:ℝ)-((1:ℝ≥0):ℝ))^4
    have hij : Integrable g (poissonMeasure 1) := integrable_poisson_centered_pow_four 1
    have hLaw := hasLaw_rankThreePoissonClockCell q
    have hi : Integrable f μ := hLaw.integrable_comp hij
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω ↦ by dsimp [f]; positivity)]
    change ENNReal.ofReal (∫ ω, (g ∘ rankThreePoissonClockCell q) ω ∂μ) = ENNReal.ofReal 4
    rw [hLaw.integral_comp Measurable.of_discrete.aestronglyMeasurable]
    congr 1
    have h4 := integral_poisson_centered_pow_four 1
    norm_num at h4
    exact h4
  have hSub : {ω | z ≤ (rankThreePoissonClockCell q ω:ℝ)} ⊆ {ω | r ≤ ENNReal.ofReal (f ω)} := by
    intro ω hω
    have h : z ≤ (rankThreePoissonClockCell q ω:ℝ) := hω
    have hh : z/2 ≤ (rankThreePoissonClockCell q ω:ℝ)-1 := by linarith
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith : 0 ≤ z/2) hh 4)
  have h := mul_meas_ge_le_lintegral (ENNReal.measurable_ofReal.comp mf) r (μ := μ)
  simp only [Function.comp_apply] at h
  rw [hI] at h
  have hNew := (ENNReal.le_div_iff_mul_le (Or.inl hr) (Or.inl hrf)).mpr (mul_comm r _ ▸ h)
  refine (measure_mono hSub).trans (hNew.trans_eq ?_)
  dsimp only [r]
  rw [← ENNReal.ofReal_div_of_pos (by positivity : 0 < (z/2)^4)]
  congr 1
  ring

private theorem tendsto_measure_rankThreeClockCell_union (R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ μ (⋃ p ∈ (univ : Finset (Fin 3)).product (range (N*R+1)),
      {ω | ε * Real.sqrt N ≤ (rankThreePoissonClockCell p ω:ℝ)})) atTop (𝓝 0) := by
  let c : ℝ := 192/ε^4
  let A (N : ℕ) := ENNReal.ofReal (c * (R+(N:ℝ)⁻¹)/(N:ℝ))
  have hInv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hA : Tendsto A atTop (𝓝 0) := by
    have hReal : Tendsto (fun N : ℕ ↦ c * (R+(N:ℝ)⁻¹)*(N:ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def,mul_zero] using (((hInv.const_add (R:ℝ)).const_mul c).mul hInv)
    have h := (ENNReal.continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto.comp hReal
    simpa only [A,Function.comp_def,← div_eq_mul_inv,mul_zero,ENNReal.ofReal_zero] using h
  have hS := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1,hS.eventually_ge_atTop (2:ℝ)] with N hN hZ
  let S := (univ : Finset (Fin 3)).product (range (N*R+1))
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun p (_ : p ∈ S) ↦
      measure_rankThreeClockCell_tail p hZ).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hCard : S.card = 3 * (N*R+1) := by
    change ((univ : Finset (Fin 3)) ×ˢ range (N*R+1)).card = _
    simp
  rw [hCard]
  change ((3 * (N*R+1):ℕ):ℝ≥0∞) * ENNReal.ofReal (64/(ε*Real.sqrt N)^4) ≤ A N
  have hE : ((3 * (N*R+1):ℕ):ℝ≥0∞) = ENNReal.ofReal ((3 * (N*R+1):ℕ):ℝ) := by norm_cast
  rw [hE,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  push_cast
  unfold c
  rw [mul_pow,show (Real.sqrt (N:ℝ))^4 = (N:ℝ)^2 by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hn'.le]]
  apply le_of_eq
  field_simp
  ring

/-- Lay out each word on a microscopic bin, with the number of realized
bins diverging faster than the resolution. This chronological driver has
the same compact-open limit as the interpolated counts. -/
theorem tendsto_rankThreeCenteredChronologicalDriver {m : ℕ → ℕ}
    (hm : ∀ R : ℕ, ∀ᶠ N : ℕ in atTop, N*R < m N) :
    Tendsto (fun N : ℕ ↦ rankThreePoissonClockProductLaw.map
      (rankThreeCenteredChronologicalDriver N (m N))) atTop (𝓝 (brownianRankedDriverLaw 2)) := by
  let X (N : ℕ) := rankThreeCenteredChronologicalDriver N (m N)
  let Y (N : ℕ) := poissonCenteredRankedDriver N (cumulativePoissonCells rankThreePoissonClockCell)
  let ν := brownianRankedDriverLaw 2
  have mX (N : ℕ) : Measurable (X N) := measurable_rankThreeCenteredChronologicalDriver _ _
  have mY (N : ℕ) : Measurable (Y N) := measurable_poissonCenteredRankedDriver _ _ fun i j ↦
    Finset.measurable_sum _ fun b _ ↦ measurable_rankThreePoissonClockCell (i,b)
  have hν : ((ν : Measure _).map id).toProbabilityMeasure = ν :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  have hY : TendstoInDistribution Y atTop id (fun _ ↦ μ) (ν : Measure _) := by
    refine ⟨fun N ↦ (mY N).aemeasurable,measurable_id.aemeasurable,?_⟩
    rw [hν]
    exact tendsto_rankThreePoissonClockWordDrivers
  have hX := tendstoInDistribution_of_compactOpen_close hY mX mY ?_
  · have h := hX.tendsto
    rw [hν] at h
    exact h
  intro K hK ε hε
  obtain ⟨R,hR⟩ := (hK.image continuous_snd).isBounded.subset_closedBall (0:ℝ)
  obtain ⟨n,hn⟩ := exists_nat_gt R
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measure_rankThreeClockCell_union n hε) (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hm n,eventually_ge_atTop 1] with N hN hN₀
  apply measure_mono
  intro ω hω
  obtain ⟨p,hp,hω⟩ := hω
  have hpos : 0 < N := hN₀
  have hp₀ : 0 < p.2 := by
    by_contra h
    rw [show X N ω p = Y N ω p from rankThreeCenteredChronologicalDriver_eq_polygonal_of_nonpos
      hpos ω p.1 (le_of_not_gt h),sub_self,abs_zero] at hω
    exact hε.not_ge hω
  have hpR : p.2 < n := by
    have hh := Metric.mem_closedBall.mp (hR (mem_image_of_mem _ hp))
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hp₀.le] at hh
    exact hh.trans_lt hn
  let k₀ := ⌊(N:ℝ)*p.2⌋.toNat
  have hN' : (0:ℝ) < N := by exact_mod_cast hpos
  have he : ((k₀:ℕ):ℝ) = (⌊(N:ℝ)*p.2⌋:ℤ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg hN'.le hp₀.le))
  have ha : rankThreeMicroEdge N k₀ ≤ p.2 := by
    unfold rankThreeMicroEdge
    rw [div_le_iff₀ hN',he,mul_comm]
    exact Int.floor_le _
  have hb : p.2 ≤ rankThreeMicroEdge N (k₀+1) := by
    unfold rankThreeMicroEdge
    rw [le_div_iff₀ hN',Nat.cast_add,Nat.cast_one,he,mul_comm]
    exact (Int.lt_floor_add_one _).le
  have hk : k₀ ≤ N*n := by
    exact_mod_cast (show (k₀:ℝ) ≤ (N:ℝ)*(n:ℝ) from by
      rw [he]; exact (Int.floor_le _).trans (mul_le_mul_of_nonneg_left hpR.le hN'.le))
  let k : Fin (m N) := ⟨k₀,hk.trans_lt hN⟩
  refine mem_iUnion.mpr ⟨(p.1,k₀),mem_iUnion.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le hk)⟩,?_⟩⟩
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hN')).mp (hω.trans
    (abs_sub_rankThreeCenteredChronologicalDriver_le_cell hpos ω p.1 k ⟨ha,hb⟩))

end HalfSpaceKPZ.Polymer
