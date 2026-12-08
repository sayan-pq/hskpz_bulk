import SixVertexJams.ArcticFreeBridgeScales
import SixVertexJams.WeakVaryingMaps

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe Brownian LineEnsemble RowBridge MeasureTheory
open scoped Topology

noncomputable section

theorem isOpen_arcticFreeModulusBad {m : ℕ} (j : Fin (m + 1)) (T ρ δ a b : ℝ) :
    IsOpen {L : Block m | arcticFreeModulusBad j T ρ δ a b L} := by
  let V := {p : UnitTime × UnitTime | physicalTime a b p.1 ∈ Icc (-T) T ∧
    physicalTime a b p.2 ∈ Icc (-T) T ∧ dist (physicalTime a b p.1) (physicalTime a b p.2) < δ}
  have he : {L : Block m | arcticFreeModulusBad j T ρ δ a b L} =
      ⋃ p : V, {L : Block m | ρ < dist (L j p.val.1) (L j p.val.2)} := by
    ext L
    simp only [mem_setOf_eq, mem_iUnion]
    exact ⟨fun ⟨s, t, hs, ht, hd, hρ⟩ => ⟨⟨(s, t), hs, ht, hd⟩, hρ⟩,
      fun ⟨⟨⟨s, t⟩, hs, ht, hd⟩, hρ⟩ => ⟨s, t, hs, ht, hd, hρ⟩⟩
  rw [he]
  exact isOpen_iUnion fun p => isOpen_lt continuous_const
    (((continuous_eval_const (x := p.val.1)).comp (continuous_apply j)).dist
      ((continuous_eval_const (x := p.val.2)).comp (continuous_apply j)))

theorem isOpen_arcticFreeGapBad {m : ℕ} (j k : Fin (m + 1)) (T δ a b : ℝ) :
    IsOpen {L : Block m | arcticFreeGapBad j k T δ a b L} := by
  let V := {t : UnitTime | physicalTime a b t ∈ Icc (-T) T}
  have he : {L : Block m | arcticFreeGapBad j k T δ a b L} =
      ⋃ t : V, {L : Block m | L j (t : UnitTime) - L k (t : UnitTime) < δ} := by
    ext L
    simp only [mem_setOf_eq, mem_iUnion]
    exact ⟨fun ⟨t, ht, hd⟩ => ⟨⟨t, ht⟩, hd⟩, fun ⟨⟨t, ht⟩, hd⟩ => ⟨t, ht, hd⟩⟩
  rw [he]
  exact isOpen_iUnion fun t => isOpen_lt
    (((continuous_eval_const (x := t.val)).comp (continuous_apply j)).sub
      ((continuous_eval_const (x := t.val)).comp (continuous_apply k))) continuous_const

theorem tendsto_weak_eventProbability_zero {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ))
    (E : ℕ → Set X) (hE : ∀ i, MeasurableSet (E i))
    (hSeq : ∀ᵐ x ∂(μ : Measure X), ∀ N : ℕ → ℕ, Tendsto N atTop atTop → ∀ z : ℕ → X,
      Tendsto z atTop (𝓝 x) → ∀ᶠ i in atTop, z i ∉ E (N i)) :
    Tendsto (fun i => (μs i : Measure X).real (E i)) atTop (𝓝 0) := by
  let f (i : ℕ) := (E i).indicator (fun _ : X => (1 : ℝ))
  have hf (i : ℕ) : Measurable (f i) := measurable_const.indicator (hE i)
  have hApprox : ∀ᵐ x ∂(μ : Measure X), ∀ N : ℕ → ℕ, Tendsto N atTop atTop → ∀ z : ℕ → X,
      (∀ i, z i ∈ (univ : Set X)) → Tendsto z atTop (𝓝 x) →
      Tendsto (fun i => f (N i) (z i)) atTop (𝓝 0) := by
    filter_upwards [hSeq] with x hx N hN z hS hz
    apply tendsto_const_nhds.congr'
    exact (hx N hN z hz).mono fun i hi => (indicator_of_notMem hi _).symm
  have hF (i : ℕ) : ∀ᵐ x ∂(μs i : Measure X), |f i x| ≤ (1 : ℝ) := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ E i
    · simp [f, indicator_of_mem hx]
    · simp [f, indicator_of_notMem hx]
  have h := tendsto_integral_of_supported_sequences hμ (S := fun _ => univ)
    (fun _ => Eventually.of_forall (fun _ => mem_univ _)) hf measurable_const hApprox zero_le_one
    hF (Eventually.of_forall fun _ => by norm_num)
  simp only [integral_zero] at h
  refine h.congr fun i => ?_
  unfold f
  rw [integral_indicator (hE i), integral_const, smul_eq_mul, mul_one, Measure.real,
    Measure.restrict_apply_univ]
  rfl

theorem physicalTime_dist {a b : ℝ} (hab : a ≤ b) (s t : UnitTime) :
    dist (physicalTime a b s) (physicalTime a b t) = (b - a) * dist s t := by
  rw [physicalTime_apply, physicalTime_apply, Real.dist_eq, show dist s t = |(s : ℝ) - t| from rfl]
  rw [show a + (b - a) * (s : ℝ) - (a + (b - a) * (t : ℝ)) =
    (b - a) * ((s : ℝ) - t) by ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)]

/-- Small-time modulus events vanish under any weakly convergent block laws. -/
theorem tendsto_arcticFreeModulus_measure_zero {m : ℕ} {μs : ℕ → ProbabilityMeasure (Block m)}
    {μ : ProbabilityMeasure (Block m)} (hμ : Tendsto μs atTop (𝓝 μ))
    {l r δ : ℕ → ℝ} {A T ρ : ℝ} (hA : 0 < A) (hρ : 0 < ρ)
    (hl : Tendsto l atTop (𝓝 (-A))) (hr : Tendsto r atTop (𝓝 A))
    (hδ : Tendsto δ atTop (𝓝 0)) (j : Fin (m + 1)) :
    Tendsto (fun i => (μs i : Measure (Block m)).real {L | arcticFreeModulusBad j T ρ (δ i) (l i) (r i) L})
      atTop (𝓝 0) := by
  apply tendsto_weak_eventProbability_zero hμ
    (fun i => {L | arcticFreeModulusBad j T ρ (δ i) (l i) (r i) L})
    (fun i => (isOpen_arcticFreeModulusBad j T ρ (δ i) (l i) (r i)).measurableSet)
  refine Eventually.of_forall fun L N hN z hz => ?_
  have hUni := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous (L j).continuous)
  obtain ⟨η, hη, hClose⟩ := hUni (ρ / 3) (by positivity)
  have hSpan := (hr.sub hl).comp hN
  have hLower := hSpan.eventually_const_lt (show A < A - -A by linarith only [hA])
  have hZ := (Metric.tendsto_nhds.mp ((continuous_apply j).continuousAt.tendsto.comp hz)) (ρ / 3) (by positivity)
  have hNear := (hδ.comp hN).eventually_lt_const (mul_pos hA hη)
  filter_upwards [hLower, hZ, hNear] with i hi hj hk
  rintro ⟨s, t, -, -, hT, hBad⟩
  change A < r (N i) - l (N i) at hi
  have hab : l (N i) ≤ r (N i) := by linarith only [hi, hA]
  rw [physicalTime_dist hab] at hT
  have hd := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hi.le dist_nonneg) (hT.trans hk)
  have hh : dist s t < η := (mul_lt_mul_iff_of_pos_left hA).mp hd
  have hL := hClose hh
  have hs := ((ContinuousMap.dist_apply_le_dist (f := z i j) (g := L j) s).trans_lt hj)
  have ht := ((ContinuousMap.dist_apply_le_dist (f := z i j) (g := L j) t).trans_lt hj)
  have hD := (dist_triangle (z i j s) (L j s) (z i j t)).trans
    (add_le_add_left (dist_triangle (L j s) (L j t) (z i j t)) _)
  rw [dist_comm (L j t)] at hD
  linarith only [hs, ht, hL, hD, hBad]

theorem abs_physicalTime_sub_bound (a b c d : ℝ) (s : UnitTime) :
    |physicalTime a b s - physicalTime c d s| ≤ |a - c| + |b - d| := by
  rw [physicalTime_apply, physicalTime_apply, show a + (b - a) * (s : ℝ) -
      (c + (d - c) * (s : ℝ)) = (1 - (s : ℝ)) * (a - c) + (s : ℝ) * (b - d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr s.property.2), abs_of_nonneg s.property.1]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ s.property.1))
    (mul_le_of_le_one_left (abs_nonneg _) s.property.2)

/-- Small-gap events vanish strictly inside the interval under a weak
limit with strictly ordered interior paths. -/
theorem tendsto_arcticFreeGap_measure_zero {m : ℕ} {μs : ℕ → ProbabilityMeasure (Block m)}
    {μ : ProbabilityMeasure (Block m)} (hμ : Tendsto μs atTop (𝓝 μ))
    {l r δ : ℕ → ℝ} {A T : ℝ} (hT : 0 ≤ T) (hTA : T < A)
    (hl : Tendsto l atTop (𝓝 (-A))) (hr : Tendsto r atTop (𝓝 A))
    (hδ : Tendsto δ atTop (𝓝 0)) (j k : Fin (m + 1))
    (hStrict : ∀ᵐ L ∂(μ : Measure (Block m)), ∀ t : UnitTime,
      0 < (t : ℝ) → (t : ℝ) < 1 → L k t < L j t) :
    Tendsto (fun i => (μs i : Measure (Block m)).real {L | arcticFreeGapBad j k T (δ i) (l i) (r i) L})
      atTop (𝓝 0) := by
  apply tendsto_weak_eventProbability_zero hμ
    (fun i => {L | arcticFreeGapBad j k T (δ i) (l i) (r i) L})
    (fun i => (isOpen_arcticFreeGapBad j k T (δ i) (l i) (r i)).measurableSet)
  filter_upwards [hStrict] with L hL N hN z hz
  let S := (A + T) / 2
  have hS₀ : 0 ≤ S := by dsimp [S]; linarith only [hT, hTA]
  have hST : T < S := by dsimp [S]; linarith only [hTA]
  have hSA : S < A := by dsimp [S]; linarith only [hTA]
  have hA : 0 < A := hT.trans_lt hTA
  let K := {s : UnitTime | |physicalTime (-A) A s| ≤ S}
  have hK : IsCompact K := (isClosed_le (physicalTime (-A) A).continuous.abs continuous_const).isCompact
  have hK' : K.Nonempty := by
    let s : UnitTime := ⟨1 / 2, by norm_num, by norm_num⟩
    refine ⟨s, ?_⟩
    change |physicalTime (-A) A s| ≤ S
    rw [physicalTime_apply]
    change |(-A) + (A - -A) * (1 / 2 : ℝ)| ≤ S
    rw [show -A + (A - -A) * (1 / 2 : ℝ) = 0 by ring, abs_zero]
    exact hS₀
  have hInside (s : UnitTime) (hs : s ∈ K) : 0 < (s : ℝ) ∧ (s : ℝ) < 1 := by
    change |physicalTime (-A) A s| ≤ S at hs
    rw [physicalTime_apply] at hs
    have hs₀ := s.property.1
    have hs₁ := s.property.2
    constructor
    · by_contra! hn
      rw [le_antisymm hn hs₀, mul_zero, add_zero, abs_neg, abs_of_pos hA] at hs
      exact (not_lt_of_ge hs) hSA
    · by_contra! hn
      rw [le_antisymm hs₁ hn, mul_one, show -A + (A - -A) = A by ring, abs_of_pos hA] at hs
      exact (not_lt_of_ge hs) hSA
  obtain ⟨p, hp, hMin⟩ := hK.exists_isMinOn hK' ((L j).continuous.sub (L k).continuous).continuousOn
  let g := L j p - L k p
  have hg : 0 < g := sub_pos.mpr (hL p (hInside p hp).1 (hInside p hp).2)
  have hLerr := (hl.sub (tendsto_const_nhds (x := -A))).abs
  have hRerr := (hr.sub (tendsto_const_nhds (x := A))).abs
  have hErr : Tendsto (fun i => |l i - -A| + |r i - A|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, add_zero] using hLerr.add hRerr
  have hPhysical := (hErr.comp hN).eventually_lt_const (sub_pos.mpr hST)
  have hρ := (hδ.comp hN).eventually_lt_const (show 0 < g / 3 by positivity)
  have hj := (Metric.tendsto_nhds.mp ((continuous_apply j).continuousAt.tendsto.comp hz))
    (g / 3) (by positivity)
  have hk := (Metric.tendsto_nhds.mp ((continuous_apply k).continuousAt.tendsto.comp hz))
    (g / 3) (by positivity)
  filter_upwards [hPhysical, hρ, hj, hk] with i hi hiρ hij hik
  rintro ⟨t, ht, hb⟩
  change |l (N i) - -A| + |r (N i) - A| < S - T at hi
  change δ (N i) < g / 3 at hiρ
  have htK : t ∈ K := by
    change |physicalTime (-A) A t| ≤ S
    have h₀ := abs_physicalTime_sub_bound (-A) A (l (N i)) (r (N i)) t
    rw [abs_sub_comm (-A), abs_sub_comm A] at h₀
    have h := abs_sub_le (physicalTime (-A) A t) (physicalTime (l (N i)) (r (N i)) t) 0
    rw [sub_zero, sub_zero] at h
    linarith only [h, h₀, hi, abs_le.mpr ht]
  have hG : g ≤ L j t - L k t := hMin htK
  have hj' := (ContinuousMap.dist_apply_le_dist (f := z i j) (g := L j) t).trans_lt hij
  have hk' := (ContinuousMap.dist_apply_le_dist (f := z i k) (g := L k) t).trans_lt hik
  rw [Real.dist_eq] at hj' hk'
  linarith only [hG, hb, hiρ, (neg_le_abs _).trans_lt hj', (le_abs_self _).trans_lt hk']

end

end SixVertexJams.WindowLowerTail
