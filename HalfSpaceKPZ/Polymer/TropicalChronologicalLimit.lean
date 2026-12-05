module

public import HalfSpaceKPZ.Polymer.TropicalChronologicalDriver
public import HalfSpaceKPZ.Polymer.CompactOpenDistribution
import HalfSpaceKPZ.Polymer.TropicalRankThreeBinError

/-! # The Brownian limit for the chronological word driver -/

noncomputable section
public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private abbrev μ (d : ℕ) := (tropicalPoissonClockLaw d : Measure (ℕ → TropicalWord d))

private theorem tendsto_measure_tropicalClockCell_union (d R : ℕ) {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun N : ℕ ↦ μ d {ω | ∃ i : Fin (d+1) × Fin (N*R+1),
      ε*Real.sqrt N ≤ (tropicalPoissonClockCell (i.1,i.2.val) ω:ℝ)}) atTop (𝓝 0) := by
  let I (N : ℕ) := Fin (d+1) × Fin (N*R+1)
  let X (N : ℕ) (i : I N) := tropicalPoissonClockCell (i.1,i.2.val)
  have hCard : ∀ᶠ N : ℕ in atTop,
      (Fintype.card (I N):ℝ) ≤ ((d+1:ℕ):ℝ)*((R+1:ℕ):ℝ)*(N:ℝ) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    have h : N*R+1 ≤ (R+1)*N := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm R N]; omega
    simpa only [I,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_assoc] using
      mul_le_mul_of_nonneg_left (show ((N*R+1:ℕ):ℝ) ≤ ((R+1:ℕ):ℝ)*(N:ℝ) by exact_mod_cast h)
        (show 0≤((d+1:ℕ):ℝ) from Nat.cast_nonneg _)
  have h := tendsto_measureReal_exists_poisson_one_count_ge_sqrt (fun _ ↦ μ d) X
    (fun _ i ↦ measurable_tropicalPoissonClockCell (i.1,i.2.val))
    (fun _ i ↦ (hasLaw_tropicalPoissonClockCell (i.1,i.2.val)).map_eq) hε hCard
  have h' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  rw [ENNReal.ofReal_zero] at h'
  exact h'.congr (fun _ ↦ ENNReal.ofReal_toReal (measure_ne_top _ _))

/-- Lay out each word on a microscopic bin, with the number of realized
bins diverging faster than the resolution. This chronological driver has
the same compact-open limit as the interpolated counts. -/
theorem tendsto_tropicalCenteredChronologicalDriver (d : ℕ) {m : ℕ → ℕ}
    (hm : ∀ R : ℕ, ∀ᶠ N : ℕ in atTop, N*R < m N) :
    Tendsto (fun N : ℕ ↦ (tropicalPoissonClockLaw d).map
      (tropicalCenteredChronologicalDriver N (m N))) atTop (𝓝 (brownianRankedDriverLaw d)) := by
  let X (N : ℕ) := tropicalCenteredChronologicalDriver (d := d) N (m N)
  let Y (N : ℕ) := poissonCenteredRankedDriver N (cumulativePoissonCells (tropicalPoissonClockCell (d := d)))
  let ν := brownianRankedDriverLaw d
  have mX (N : ℕ) : Measurable (X N) := measurable_tropicalCenteredChronologicalDriver _ _
  have mY (N : ℕ) : Measurable (Y N) := measurable_poissonCenteredRankedDriver _ _ fun i j ↦
    Finset.measurable_sum _ fun b _ ↦ measurable_tropicalPoissonClockCell (i,b)
  have hν : ((ν : Measure _).map id).toProbabilityMeasure = ν :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  have hY : TendstoInDistribution Y atTop id (fun _ ↦ μ d) (ν : Measure _) := by
    refine ⟨fun N ↦ (mY N).aemeasurable,measurable_id.aemeasurable,?_⟩
    rw [hν]
    exact tendsto_tropicalPoissonClockWordDrivers d
  have hX := tendstoInDistribution_of_compactOpen_close hY mX mY ?_
  · have h := hX.tendsto
    rw [hν] at h
    exact h
  intro K hK ε hε
  obtain ⟨R,hR⟩ := (hK.image continuous_snd).isBounded.subset_closedBall (0:ℝ)
  obtain ⟨n,hn⟩ := exists_nat_gt R
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measure_tropicalClockCell_union d n hε) (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hm n,eventually_ge_atTop 1] with N hN hN₀
  apply measure_mono
  intro ω hω
  obtain ⟨p,hp,hω⟩ := hω
  have hpos : 0 < N := hN₀
  have hp₀ : 0 < p.2 := by
    by_contra h
    rw [show X N ω p = Y N ω p from tropicalCenteredChronologicalDriver_eq_polygonal_of_nonpos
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
  have ha : tropicalMicroEdge N k₀ ≤ p.2 := by
    unfold tropicalMicroEdge
    rw [div_le_iff₀ hN',he,mul_comm]
    exact Int.floor_le _
  have hb : p.2 ≤ tropicalMicroEdge N (k₀+1) := by
    unfold tropicalMicroEdge
    rw [le_div_iff₀ hN',Nat.cast_add,Nat.cast_one,he,mul_comm]
    exact (Int.lt_floor_add_one _).le
  have hk : k₀ ≤ N*n := by
    exact_mod_cast (show (k₀:ℝ) ≤ (N:ℝ)*(n:ℝ) from by
      rw [he]; exact (Int.floor_le _).trans (mul_le_mul_of_nonneg_left hpR.le hN'.le))
  let k : Fin (m N) := ⟨k₀,hk.trans_lt hN⟩
  refine ⟨(p.1,⟨k₀,Nat.lt_succ_of_le hk⟩),?_⟩
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hN')).mp (hω.trans
    (abs_sub_tropicalCenteredChronologicalDriver_le_cell hpos ω p.1 k ⟨ha,hb⟩))

end HalfSpaceKPZ.Polymer
