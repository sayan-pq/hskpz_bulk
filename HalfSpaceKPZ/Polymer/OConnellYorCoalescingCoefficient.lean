module

public import HalfSpaceKPZ.Polymer.OConnellYorOccupationNormalization
public import HalfSpaceKPZ.Polymer.OConnellYorPoissonOccupationMeasurable

/-! # Zero-extended coefficients for the coalescing O'Connell–Yor limit -/

noncomputable section

public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The initial consecutive configuration in the minimal box for the terminal pin. -/
@[expose] def oyCoalescingStartPin (m k : ℕ) : ↥(oyBoundedConfigurations (m+1) (k+m)) :=
  ⟨oyConsecutiveParticleConfiguration (m+1) 0,mem_oyBoundedConfigurations.mpr (fun i ↦ by
    dsimp [oyConsecutiveParticleConfiguration]; have := i.isLt; omega)⟩

/-- The displaced consecutive configuration in its minimal box. -/
@[expose] def oyCoalescingEndPin (m k : ℕ) : ↥(oyBoundedConfigurations (m+1) (k+m)) :=
  ⟨oyConsecutiveParticleConfiguration (m+1) k,mem_oyBoundedConfigurations.mpr (fun i ↦ by
    dsimp [oyConsecutiveParticleConfiguration]; have := i.isLt; omega)⟩

/-- Actual normalized rescaled multipath Wick partition, with the fixed initial
physical position at the origin and the terminal pin closing the ordered box. -/
@[expose] def oyCoalescingWickPartition (m N k : ℕ) (t : ℝ) : Lp ℝ 2 whiteNoiseLaw :=
  oyRescaledNonintersectingWickPartitionL2 (oyCoalescingStartPin m k).val (oyCoalescingEndPin m k).val
    N (oyDiffusiveTemperature N) (N^2) 0 t

/-- Ordered points with times in the open physical interval. -/
@[expose] def oyCoalescingTimeSupport (n : ℕ) (t : ℝ) : Set (Fin n → ℝ × ℝ) :=
  orderedSimplex n ∩ ⋂ j : Fin n, {z | (z j).2 ∈ Ioo 0 t}

theorem measurableSet_oyCoalescingTimeSupport (n : ℕ) (t : ℝ) :
    MeasurableSet (oyCoalescingTimeSupport n t) :=
  (measurableSet_orderedSimplex n).inter (MeasurableSet.iInter fun j ↦
    measurableSet_Ioo.preimage (measurable_snd.comp (measurable_pi_apply j)))

/-- The lattice occupation density, extended by zero outside the ordered
physical time interval. -/
@[expose] def oyCoalescingOrderCoefficient (m r N k : ℕ) (t : ℝ) (z : Fin (r+1) → ℝ × ℝ) : ℝ :=
  (oyCoalescingTimeSupport (r+1) t).indicator (fun z ↦
    oyDiffusivePinnedOccupation N t (fun j ↦ (z j).2) (oyCoalescingStartPin m k) (oyCoalescingEndPin m k)
      (N^2) (fun j ↦ (z j).1)) z

/-- The Gaussian bridge occupation target, extended by zero with the same
time convention as the lattice coefficient. -/
@[expose] def oyGaussianCoalescingOrderCoefficient (m r : ℕ) (t x : ℝ) (z : Fin (r+1) → ℝ × ℝ) : ℝ :=
  (oyCoalescingTimeSupport (r+1) t).indicator (fun z ↦
    oyGaussianBridgeStripOccupation m (fun j ↦ (z j).2) t x (fun j ↦ (z j).1)) z

theorem measurable_oyCoalescingOrderCoefficient (m r N k : ℕ) (t : ℝ) :
    Measurable (oyCoalescingOrderCoefficient m r N k t) := by
  apply Measurable.indicator _ (measurableSet_oyCoalescingTimeSupport (r+1) t)
  unfold oyDiffusivePinnedOccupation
  exact (measurable_oyPoissonBridgeStripOccupation_comp (N:ℝ≥0)
    (oyCoalescingStartPin m k) (oyCoalescingEndPin m k) (N^2)
    (Measurable.of_eval fun j ↦ measurable_snd.comp (measurable_pi_apply j))
    (Measurable.of_eval fun j ↦ (measurable_oyDiffusivePoint N).fst.comp (measurable_pi_apply j))).const_mul _

theorem measurable_oyGaussianCoalescingOrderCoefficient (m r : ℕ) (t x : ℝ) :
    Measurable (oyGaussianCoalescingOrderCoefficient m r t x) := by
  apply Measurable.indicator _ (measurableSet_oyCoalescingTimeSupport (r+1) t)
  exact measurable_oyGaussianBridgeStripOccupation_comp
    (Measurable.of_eval fun j ↦ measurable_snd.comp (measurable_pi_apply j))
    (Measurable.of_eval fun j ↦ measurable_fst.comp (measurable_pi_apply j))

private theorem oyHistoryOccupation_eq_zero_of_outside {m : ℕ} {a b : OYParticleConfiguration m}
    (β : ℝ) (L : ℕ) (p : OYJumpHistory a b) {t : ℝ} (ht : 0 < t)
    {u : Fin p.length → ℝ} (hu : u ∈ oyJumpSimplex p.length 0 t) {z : ℝ × ℝ}
    (hz : z.2 ∉ Ioc 0 t) : oyHistoryOccupation β L p 0 t u z = 0 := by
  have hTimes := oyPathTimes_mem_lineEnsembleJumpTimes ht hu
  unfold oyHistoryOccupation
  rw [Finset.sum_eq_zero, mul_zero]
  intro i _
  apply indicator_of_notMem
  intro h
  have hEnd : oyPathTimes 0 t u i.1.succ ≤ t :=
    (hTimes.1 (Fin.le_last i.1.succ)).trans_eq hTimes.2.2
  exact hz ⟨(hTimes.2.1 ▸ hTimes.1 (Fin.zero_le i.1.castSucc)).trans_lt h.2.1,h.2.2.trans hEnd⟩

theorem ae_oyCoalescingOrderCoefficient_eq_actual {m r N k : ℕ} (hN : 0 < N)
    (hk : k+m ≤ N^2) {t : ℝ} (ht : 0 < t) :
    ⇑(orderedWienerCoefficient (r+1) (oyCoalescingWickPartition m N k t)).val =ᵐ[volume]
      oyCoalescingOrderCoefficient m r N k t := by
  let a := oyCoalescingStartPin m k
  let b := oyCoalescingEndPin m k
  let L := N^2
  let β := oyDiffusiveTemperature N
  have hL (i : Fin (m+1)) : b.val.level i ≤ L :=
    (mem_oyBoundedConfigurations.mp b.property i).trans hk
  have hRaw := ae_orderedWienerCoefficient_oyRescaledNonintersectingWickPartitionL2
    a.val b.val hN β L (r+1) hL le_rfl ht
  have hAct := ae_orderedWienerCoefficient_oyRescaledNonintersectingWickPartitionL2_eq_diffusivePinnedOccupation
    (r := r) hN a b L hk ht
  have hTime : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.2 ≠ t := by
    rw [ae_iff]
    simp only [not_ne_iff]
    rw [show {p : ℝ × ℝ | p.2 = t} = (univ : Set ℝ) ×ˢ {t} by ext p; simp]
    change ((volume : Measure ℝ).prod volume) _ = 0
    rw [Measure.prod_prod,measure_singleton,mul_zero]
  have hTimeNe : ∀ᵐ z ∂(volume : Measure (Fin (r+1) → ℝ × ℝ)), ∀ j, (z j).2 ≠ t :=
    ae_all_iff.mpr fun j ↦ (Measure.quasiMeasurePreserving_eval (fun _ : Fin (r+1) ↦
      (volume : Measure (ℝ × ℝ))) j).ae hTime
  filter_upwards [hRaw,hAct,hTimeNe] with z hRaw hAct hNe
  unfold oyCoalescingOrderCoefficient
  by_cases h : z ∈ oyCoalescingTimeSupport (r+1) t
  · rw [indicator_of_mem h]
    exact hAct h.1 (fun j ↦ Set.mem_iInter.mp h.2 j)
  rw [indicator_of_notMem h]
  change (orderedWienerCoefficient (r+1) (oyRescaledNonintersectingWickPartitionL2 a.val b.val N β L 0 t)).val z = 0
  rw [hRaw]
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro p _
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Fin p.length → ℝ)))
    (isOpen_oyJumpSimplex p.length 0 t).measurableSet] with u hu
  by_cases hOrder : z ∈ orderedSimplex (r+1)
  · rw [indicator_of_mem hOrder]
    have hOutside : ¬ ∀ j, (z j).2 ∈ Ioo 0 t := fun hInt ↦ h ⟨hOrder,Set.mem_iInter.mpr hInt⟩
    obtain ⟨j,hj⟩ := not_forall.mp hOutside
    refine prod_eq_zero (mem_univ j) ?_
    apply oyHistoryOccupation_eq_zero_of_outside _ _ _ ht hu
    exact fun hz ↦ hj ⟨hz.1,hz.2.lt_of_ne (hNe j)⟩
  · exact indicator_of_notMem hOrder _

theorem tendsto_oyCoalescingOrderCoefficient {m r : ℕ} {t x : ℝ} {k : ℕ → ℕ}
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/Real.sqrt (N:ℝ)) atTop (𝓝 x))
    (z : Fin (r+1) → ℝ × ℝ) :
    Tendsto (fun N ↦ oyCoalescingOrderCoefficient m r N (k N) t z) atTop
      (𝓝 (oyGaussianCoalescingOrderCoefficient m r t x z)) := by
  by_cases hz : z ∈ oyCoalescingTimeSupport (r+1) t
  · simp only [oyCoalescingOrderCoefficient,oyGaussianCoalescingOrderCoefficient,indicator_of_mem hz]
    exact tendsto_oyPoissonBridgeStripOccupation_scaled (fun j ↦ (z j).2) hz.1
      (Set.mem_iInter.mp hz.2 0).1 (Set.mem_iInter.mp hz.2 (Fin.last r)).2 hk hx
      (eventually_oyPoissonTerminalBox_le_sq m hk) (fun N ↦ oyCoalescingStartPin m (k N))
      (fun N ↦ oyCoalescingEndPin m (k N)) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun j ↦ (z j).1)
  · simp only [oyCoalescingOrderCoefficient,oyGaussianCoalescingOrderCoefficient,indicator_of_notMem hz]
    exact tendsto_const_nhds

end HalfSpaceKPZ.Polymer
