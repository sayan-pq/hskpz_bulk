module

public import HalfSpaceKPZ.Polymer.KPZTheorem14

/-! # Sharpness of the bulk boundary-strength assumption -/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- If the boundary strength is at least a fixed multiple of the bulk
distance along a sequence, the height in (1.6) at `(0,0;0,t)` diverges
for every supercritical duration on that sequence. -/
theorem tendsto_measure_bulkOrigin_le_zero_of_boundary_strength
    (R : ∀ α : ℝ, ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (β μ : Ioi (0:ℝ) → ℝ) (hβ₀ : ∀ T, 0 < β T) (hβ : Tendsto β atTop atTop)
    (τ : ℕ → Ioi (0:ℝ)) (hτ : Tendsto τ atTop atTop)
    {c : ℝ} (hc : 0 < c) (hμ : ∀ n, μ (τ n) ≤ -(c*β (τ n)))
    {t : ℝ} (ht : 4/c < t) :
    let ht₀ : 0 < t := (div_pos (by norm_num) hc).trans ht
    let e : SHEEndpointDomain univ := ⟨((0,0),(0,t)),mem_univ _,mem_univ _,ht₀⟩
    ∀ M : ℝ, Tendsto (fun n ↦ whiteNoiseLaw {ω |
      let T := τ n
      let α := μ T/(T:ℝ)^(1/3:ℝ)
      2^(1/3:ℝ)/(T:ℝ)^(1/3:ℝ)*
        (log ((R α).kernel (bulkClippedEndpoints T.property (β T) e) ω)+(T:ℝ)*t/24) ≤ M}) atTop (𝓝 0) := by
  intro ht₀ e M
  let D := nonempty_continuousSHEVersion_dirichlet.some
  let F := nonempty_continuousSHEVersion_full.some
  let k : ℝ := 2^(1/3:ℝ)
  have hk : 0 < k := rpow_pos_of_pos two_pos _
  have hDiv := ((theorem1_4b R β hβ₀ hβ hc ht).2 (M/k)).comp hτ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hDiv
  · exact Eventually.of_forall fun _ ↦ zero_le
  · apply Eventually.of_forall
    intro n
    let T := τ n
    let α := μ T/(T:ℝ)^(1/3:ℝ)
    let α₀ := phaseRobinParameter T (β T) c
    let v := phaseEndpoint T.property (hβ₀ T) ht₀
    have hPower : 0 < (T:ℝ)^(1/3:ℝ) := rpow_pos_of_pos T.property _
    have hOrder : α ≤ α₀ := by
      unfold α α₀ phaseRobinParameter
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (hμ n) hPower.le
    have hE : bulkClippedEndpoints T.property (β T) e = v := by
      apply Subtype.ext
      have hPos : 0 ≤ β T*(T:ℝ)^(2/3:ℝ) :=
        mul_nonneg (hβ₀ T).le (rpow_nonneg T.property.le _)
      simp [bulkClippedEndpoints,bulkRescaledPosition,e,v,phaseEndpoint,mul_comm,max_eq_right hPos]
    apply measure_mono_ae
    filter_upwards [ae_continuousSHEVersion_order hOrder D F (R α) (R α₀),
      (R α₀).ae_pos_robin α₀] with ω ho hp hω
    have hLog := log_le_log (hp v) (ho v).2.2.2
    have hHeight : phaseRobinHeight T.property (hβ₀ T) ht₀ (R α₀) ω ≤
        phaseNormalizedLog T t ((R α).kernel v ω) :=
      div_le_div_of_nonneg_right (add_le_add_left hLog _) hPower.le
    change k/(T:ℝ)^(1/3:ℝ)*(log ((R α).kernel (bulkClippedEndpoints T.property (β T) e) ω)+
      (T:ℝ)*t/24) ≤ M at hω
    rw [hE,div_mul_eq_mul_div,mul_div_assoc] at hω
    exact hHeight.trans ((le_div_iff₀ hk).mpr (by simpa only [phaseNormalizedLog,mul_comm] using hω))

/-- Failure of the small-boundary condition in Theorem 1.3 gives a
diverging scaling sequence and a supercritical duration threshold. -/
theorem exists_bulkOrigin_divergent_subsequence_of_not_small_boundary
    (R : ∀ α : ℝ, ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (β μ : Ioi (0:ℝ) → ℝ) (hβ₀ : ∀ T, 0 < β T) (hβ : Tendsto β atTop atTop)
    (hμ : ¬Tendsto (fun T ↦ max (-μ T) 0/β T) atTop (𝓝 0)) :
    ∃ (c : ℝ) (hc : 0 < c) (τ : ℕ → Ioi (0:ℝ)), Tendsto τ atTop atTop ∧
      ∀ t, ∀ ht : 4/c < t,
        let ht₀ : 0 < t := (div_pos (by norm_num) hc).trans ht
        let e : SHEEndpointDomain univ := ⟨((0,0),(0,t)),mem_univ _,mem_univ _,ht₀⟩
        ∀ M : ℝ, Tendsto (fun n ↦ whiteNoiseLaw {ω |
          let T := τ n
          let α := μ T/(T:ℝ)^(1/3:ℝ)
          2^(1/3:ℝ)/(T:ℝ)^(1/3:ℝ)*
            (log ((R α).kernel (bulkClippedEndpoints T.property (β T) e) ω)+(T:ℝ)*t/24) ≤ M}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hμ
  push Not at hμ
  obtain ⟨c,hc,hBad⟩ := hμ
  have hBound : ∃ᶠ T : Ioi (0:ℝ) in atTop, μ T ≤ -(c*β T) := by
    have hb (T : Ioi (0:ℝ)) : dist (max (-μ T) 0/β T) 0 = max (-μ T) 0/β T := by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (le_max_right _ _) (hβ₀ T).le)]
    refine hBad.mono fun T hT ↦ ?_
    rw [hb] at hT
    have hx := (le_div_iff₀ (hβ₀ T)).mp hT
    have hNeg : -μ T > 0 := by
      by_contra! h
      rw [max_eq_right h] at hx
      exact (mul_pos hc (hβ₀ T)).not_ge hx
    rw [max_eq_left hNeg.le] at hx
    linarith only [hx]
  choose τ hτ₁ hτ₂ using fun n : ℕ ↦ frequently_atTop.mp hBound
    (⟨(n:ℝ)+1,by change 0 < (n:ℝ)+1; positivity⟩ : Ioi (0:ℝ))
  have hτ : Tendsto τ atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro T
    obtain ⟨m,hm⟩ := exists_nat_ge (T:ℝ)
    refine ⟨m,fun n hn ↦ ?_⟩
    have hn' : (m:ℝ) ≤ n := Nat.cast_le.mpr hn
    change (T:ℝ) ≤ (τ n:ℝ)
    exact hm.trans (hn'.trans ((le_add_of_nonneg_right zero_le_one).trans (hτ₁ n)))
  exact ⟨c,hc,τ,hτ,fun _ ht ↦ tendsto_measure_bulkOrigin_le_zero_of_boundary_strength
    R β μ hβ₀ hβ τ hτ hc hτ₂ ht⟩

/-- Without the boundary-strength condition, the rescaled fields
cannot converge weakly to a probability law on continuous fields. -/
theorem not_tendstoInDistribution_bulk_of_not_small_boundary
    (R : ∀ α : ℝ, ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (β μ : Ioi (0:ℝ) → ℝ) (hβ₀ : ∀ T, 0 < β T) (hβ : Tendsto β atTop atTop)
    (hμ : ¬Tendsto (fun T ↦ max (-μ T) 0/β T) atTop (𝓝 0))
    (X : Ioi (0:ℝ) → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (hX : ∀ T, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e,
      X T ω e = 2^(1/3:ℝ)/(T:ℝ)^(1/3:ℝ)*
        (log ((R (μ T/(T:ℝ)^(1/3:ℝ))).kernel (bulkClippedEndpoints T.property (β T) e) ω)
          +(T:ℝ)*(e.val.2.2-e.val.1.2)/24))
    (ν : ProbabilityMeasure C(SHEEndpointDomain univ,ℝ)) :
    ¬TendstoInDistribution X atTop id (fun _ ↦ whiteNoiseLaw) ν.toMeasure := by
  intro hLim
  obtain ⟨c,hc,τ,hτ,hDiv⟩ := exists_bulkOrigin_divergent_subsequence_of_not_small_boundary
    R β μ hβ₀ hβ hμ
  let t : ℝ := 4/c+1
  have ht : 4/c < t := lt_add_of_pos_right _ zero_lt_one
  have ht₀ : 0 < t := (div_pos (by norm_num) hc).trans ht
  let e : SHEEndpointDomain univ := ⟨((0,0),(0,t)),mem_univ _,mem_univ _,ht₀⟩
  let E (f : C(SHEEndpointDomain univ,ℝ)) := f e
  have cE : Continuous E := continuous_eval_const e
  let ρ := ν.toMeasure.map E
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff cE.measurable.aemeasurable).mpr inferInstance
  have h := (hLim.continuous_comp cE).tendsto.comp hτ
  let U (m : ℕ) : Set ℝ := Iio m
  have hZero (m : ℕ) : ρ (U m) = 0 := by
    have hOpen : IsOpen (U m) := isOpen_Iio
    apply le_antisymm _ zero_le
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    rw [zero_add]
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hOpen).trans (liminf_le_of_frequently_le' ?_)
    apply Eventually.frequently
    filter_upwards [ENNReal.tendsto_nhds_zero.mp (hDiv t ht m) ε (ENNReal.coe_pos.mpr hε)] with n hn
    change (whiteNoiseLaw.map (E ∘ X (τ n))) (U m) ≤ _
    rw [Measure.map_apply_of_aemeasurable (cE.measurable.comp_aemeasurable
      (hLim.forall_aemeasurable _)) hOpen.measurableSet]
    refine (measure_mono_ae ?_).trans hn
    filter_upwards [hX (τ n)] with ω hω hU
    have hHeight : X (τ n) ω e < m := hU
    rw [hω] at hHeight
    simpa only [e,sub_zero] using hHeight.le
  have hCover : (⋃ m, U m) = univ := by
    ext x
    simp only [mem_univ,iff_true,mem_iUnion,U,mem_Iio]
    exact exists_nat_gt x
  have hTotal := measure_iUnion_le (μ := ρ) U
  rw [hCover,measure_univ] at hTotal
  simp only [hZero,tsum_zero] at hTotal
  exact one_ne_zero (le_antisymm hTotal zero_le)

end HalfSpaceKPZ.Polymer
