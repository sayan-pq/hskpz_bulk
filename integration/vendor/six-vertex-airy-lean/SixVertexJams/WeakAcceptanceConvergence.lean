import SixVertexJams.WeakTubeTransfer

namespace SixVertexJams

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

noncomputable section

private theorem eventually_lt_measureReal_open {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) {G : Set X} (hG : IsOpen G)
    {r : ℝ} (hr : r < (μ : Measure X).real G) :
    ∀ᶠ n in atTop, r < (μs n : Measure X).real G := by
  by_cases h : r < 0
  · exact Eventually.of_forall fun n => h.trans_le measureReal_nonneg
  · have hr0 : 0 ≤ r := le_of_not_gt h
    have h₁ := (ENNReal.ofReal_lt_iff_lt_toReal hr0 (measure_ne_top _ _)).mpr hr
    have h₂ := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG
    exact (eventually_lt_of_lt_liminf (h₁.trans_le h₂)).mono fun n hn =>
      (ENNReal.ofReal_lt_iff_lt_toReal hr0 (measure_ne_top _ _)).mp hn

private theorem eventually_lt_bound_from_open_cover {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) (U : ℕ → Set X) (hMono : Monotone U)
    (hOpen : ∀ k, IsOpen (U k)) (z : ℕ → ℝ)
    (hBound : ∀ k, ∀ᶠ n in atTop, (μs n : Measure X).real (U k) ≤ z n)
    {r : ℝ} (hr : r < (μ : Measure X).real (⋃ k, U k)) :
    ∀ᶠ n in atTop, r < z n := by
  have hOne : ∃ k, r < (μ : Measure X).real (U k) := by
    by_cases h : r < 0
    · exact ⟨0, h.trans_le measureReal_nonneg⟩
    · have hr0 : 0 ≤ r := le_of_not_gt h
      have hμr : ENNReal.ofReal r < (μ : Measure X) (⋃ k, U k) :=
        (ENNReal.ofReal_lt_iff_lt_toReal hr0 (measure_ne_top _ _)).mpr hr
      rw [hMono.measure_iUnion] at hμr
      obtain ⟨k, hk⟩ := lt_iSup_iff.mp hμr
      exact ⟨k, (ENNReal.ofReal_lt_iff_lt_toReal hr0 (measure_ne_top _ _)).mp hk⟩
  obtain ⟨k, hk⟩ := hOne
  filter_upwards [eventually_lt_measureReal_open hμ (hOpen k) hk, hBound k] with n hn hn'
  exact hn.trans_le hn'

/-- Accepted draw laws converge by Portmanteau if their exact acceptance
regions and rejection regions exhaust the limiting law, up to a null set.
The weight may vary in the remaining region. -/
theorem tendsto_accepted_probability_of_weak_limits {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : ProbabilityMeasure X} {μs νs : ℕ → ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) (U V : ℕ → Set X)
    (hU : Monotone U) (hV : Monotone V) (hUo : ∀ k, IsOpen (U k)) (hVo : ∀ k, IsOpen (V k))
    (hCover : (μ : Measure X).real (⋃ k, U k) + (μ : Measure X).real (⋃ k, V k) = 1)
    (hPos : 0 < (μ : Measure X).real (⋃ k, U k)) (z : ℕ → ℝ)
    (hUpper : ∀ k, ∀ᶠ n in atTop, z n ≤ 1 - (μs n : Measure X).real (V k))
    (hLower : ∀ G, IsOpen G → ∀ k, ∀ᶠ n in atTop,
      (μs n : Measure X).real (G ∩ U k) ≤ z n * (νs n : Measure X).real G)
    (hLaw : ∀ G, IsOpen G →
      (μ : Measure X).real (⋃ k, U k) * (ν : Measure X).real G =
        (μ : Measure X).real (G ∩ ⋃ k, U k)) :
    Tendsto z atTop (𝓝 ((μ : Measure X).real (⋃ k, U k))) ∧ Tendsto νs atTop (𝓝 ν) := by
  have hLower' : ∀ r < (μ : Measure X).real (⋃ k, U k), ∀ᶠ n in atTop, r < z n := by
    intro r hr
    refine eventually_lt_bound_from_open_cover hμ U hU hUo z ?_ hr
    intro k
    simpa using hLower (Set.univ : Set X) isOpen_univ k
  have hUpper' : ∀ r > (μ : Measure X).real (⋃ k, U k), ∀ᶠ n in atTop, z n < r := by
    intro r hr
    have hRej : 1 - r < (μ : Measure X).real (⋃ k, V k) := by linarith only [hr, hCover]
    have hDrag : ∀ k, ∀ᶠ n in atTop, (μs n : Measure X).real (V k) ≤ 1 - z n := by
      intro k
      exact (hUpper k).mono fun n hn => by linarith only [hn]
    have hB := eventually_lt_bound_from_open_cover hμ V hV hVo (fun n => 1 - z n) hDrag hRej
    exact hB.mono fun n hn => by linarith only [hn]
  have hz : Tendsto z atTop (𝓝 ((μ : Measure X).real (⋃ k, U k))) :=
    tendsto_order.mpr ⟨hLower', hUpper'⟩
  refine ⟨hz, tendsto_of_forall_isOpen_le_liminf_nat ?_⟩
  intro G hGo
  by_contra! hbad
  obtain ⟨q, hqL, hqG⟩ := exists_between hbad
  have hq : (q : ℝ) < (ν : Measure X).real G := by simpa using hqG
  let d := (μ : Measure X).real (⋃ k, U k)
  have hq' := mul_lt_mul_of_pos_left hq hPos
  rw [hLaw G hGo] at hq'
  obtain ⟨r, hrq, hrG⟩ := exists_between hq'
  let E (k : ℕ) : Set X := G ∩ U k
  have hE : Monotone E := fun k l h _ ht => ⟨ht.1, hU h ht.2⟩
  have hEo (k : ℕ) : IsOpen (E k) := hGo.inter (hUo k)
  have hEq : (⋃ k, E k) = G ∩ ⋃ k, U k := by simp only [E, Set.inter_iUnion]
  have hrE : r < (μ : Measure X).real (⋃ k, E k) := by rwa [hEq]
  have hEv1 := eventually_lt_bound_from_open_cover hμ E hE hEo
    (fun n => z n * (νs n : Measure X).real G) (hLower G hGo) hrE
  have hEv2 : ∀ᶠ n in atTop, z n * (q : ℝ) < r :=
    (tendsto_order.mp (hz.mul tendsto_const_nhds)).2 _ hrq
  have hEv3 : ∀ᶠ n in atTop, 0 < z n := hLower' 0 hPos
  have hEv : ∀ᶠ n in atTop, q ≤ νs n G := by
    filter_upwards [hEv1, hEv2, hEv3] with n h₁ h₂ h₃
    have h' := (lt_of_mul_lt_mul_left (h₂.trans h₁) h₃.le).le
    simpa using h'
  have hBound : IsBoundedUnder (· ≤ ·) (atTop : Filter ℕ) (fun n => νs n G) :=
    isBoundedUnder_of ⟨1, by simp⟩
  exact (not_le_of_gt hqL) (le_liminf_of_le hBound.isCoboundedUnder_ge hEv)

private theorem finiteMeasureReal_eq_mass_mul_normalize {X : Type*} [MeasurableSpace X]
    [Nonempty X] (ρ : FiniteMeasure X) (A : Set X) :
    (ρ : Measure X).real A = (ρ.mass : ℝ) * (ρ.normalize : Measure X).real A := by
  rw [ProbabilityMeasure.measureReal_eq_coe_coeFn]
  change ((ρ A : ℝ≥0) : ℝ) = _
  exact_mod_cast ρ.self_eq_mass_mul_normalize A

/-- Weak convergence of the unnormalized accepted draw measures. The
hypotheses state exact acceptance and rejection on increasing open regions. -/
theorem tendsto_reweighted_finiteMeasure_of_open_covers {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) (ρs : ℕ → FiniteMeasure X)
    (U V : ℕ → Set X) (hU : Monotone U) (hV : Monotone V)
    (hUo : ∀ k, IsOpen (U k)) (hVo : ∀ k, IsOpen (V k))
    (hCover : (μ : Measure X).real (⋃ k, U k) + (μ : Measure X).real (⋃ k, V k) = 1)
    (hPos : 0 < (μ : Measure X).real (⋃ k, U k))
    (hDom : ∀ n, (ρs n : Measure X) ≤ (μs n : Measure X))
    (hAccept : ∀ G, IsOpen G → ∀ k, ∀ᶠ n in atTop,
      (μs n : Measure X) (G ∩ U k) ≤ (ρs n : Measure X) G)
    (hReject : ∀ k, ∀ᶠ n in atTop, (ρs n : Measure X) (V k) = 0) :
    Tendsto ρs atTop (𝓝 (⟨(μ : Measure X).restrict (⋃ k, U k), inferInstance⟩ : FiniteMeasure X)) := by
  let ρ : FiniteMeasure X := ⟨(μ : Measure X).restrict (⋃ k, U k), inferInstance⟩
  let z (n : ℕ) : ℝ := (ρs n).mass
  have hUpper (k : ℕ) : ∀ᶠ n in atTop, z n ≤ 1 - (μs n : Measure X).real (V k) := by
    filter_upwards [hReject k] with n h0
    have hm : MeasurableSet (V k) := (hVo k).measurableSet
    have hZ := measureReal_add_measureReal_compl (μ := (ρs n : Measure X)) hm
    have hZ0 : (ρs n : Measure X).real (V k) = 0 := by rw [Measure.real, h0, ENNReal.toReal_zero]
    have hμsplit := measureReal_add_measureReal_compl (μ := (μs n : Measure X)) hm
    have hDom' := ENNReal.toReal_mono (measure_ne_top _ _)
      ((Measure.le_iff'.mp (hDom n)) (V k)ᶜ)
    change (ρs n : Measure X).real (V k)ᶜ ≤ (μs n : Measure X).real (V k)ᶜ at hDom'
    change (ρs n : Measure X).real univ ≤ _
    have hOne : (μs n : Measure X).real Set.univ = 1 := by simp [Measure.real]
    rw [hOne] at hμsplit
    linarith only [hZ, hZ0, hμsplit, hDom']
  have hLower (G : Set X) (hG : IsOpen G) (k : ℕ) :
      ∀ᶠ n in atTop, (μs n : Measure X).real (G ∩ U k) ≤ z n * ((ρs n).normalize : Measure X).real G := by
    filter_upwards [hAccept G hG k] with n hn
    rw [← finiteMeasureReal_eq_mass_mul_normalize]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hn
  have hMass : (ρ.mass : ℝ) = (μ : Measure X).real (⋃ k, U k) := by
    change (((μ : Measure X).restrict (⋃ k, U k)) Set.univ).toReal = _
    rw [Measure.restrict_apply_univ, Measure.real]
  have hLaw (G : Set X) (hG : IsOpen G) :
      (μ : Measure X).real (⋃ k, U k) * (ρ.normalize : Measure X).real G =
        (μ : Measure X).real (G ∩ ⋃ k, U k) := by
    rw [← hMass, ← finiteMeasureReal_eq_mass_mul_normalize]
    change (((μ : Measure X).restrict (⋃ k, U k)) G).toReal = _
    rw [Measure.restrict_apply hG.measurableSet, Measure.real]
  obtain ⟨hZ, hWeak⟩ := tendsto_accepted_probability_of_weak_limits hμ U V
    hU hV hUo hVo hCover hPos z hUpper hLower hLaw
  apply ρ.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass hWeak
  apply NNReal.tendsto_coe.mp
  rwa [hMass]

end

end SixVertexJams
