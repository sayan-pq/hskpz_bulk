module

public import HalfSpaceKPZ.Polymer.KPZHardExteriorCouplingObstruction

/-! # A centered query forces uniform taper tolerance -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem exists_cdf_shift_gap (law : Measure ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, cdf law (t-δ) < cdf law t := by
  by_contra! h
  obtain ⟨t,ht⟩ := ((tendsto_cdf_atTop law).eventually_const_lt (by norm_num : (1/2:ℝ) < 1)).exists
  have hS : Tendsto (fun n : ℕ ↦ t-(n:ℝ)*δ) atTop atBot := by
    simpa only [sub_eq_add_neg,Function.comp_def] using
      (tendsto_atBot_add_const_left _ t
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)))
  obtain ⟨n,hn⟩ := ((tendsto_cdf_atBot law).comp hS |>.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)).exists
  have hStep (k : ℕ) : cdf law t ≤ cdf law (t-(k:ℝ)*δ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := ih.trans (h (t-(k:ℝ)*δ))
      convert hh using 2
      push_cast
      ring
  exact hn.not_ge (ht.le.trans (hStep n))

private theorem cdf_top_le_of_good_endpoint
    {J : Type*} {x : J → ℝ} {μ ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (S : KPZHardAffineExteriorTaperSequence x μ ν) {law : Measure ℝ} [IsProbabilityMeasure law]
    (n : ℕ) (a d t : ℝ)
    (hμ : μ.toMeasure.map (kpzRestoredRankReadout 0 a) = law)
    (hν : ν.toMeasure.map (kpzRestoredRankReadout 0 a) = law)
    (hPin : ∀ᵐ z ∂(S.coupling n).toMeasure, z ∈ S.good n → z.1 0 a ≤ z.2 0 a+d) :
    cdf law t ≤ cdf law (t+d)+(S.coupling n).toMeasure.real (S.good n)ᶜ := by
  let π := (S.coupling n).toMeasure
  let X := kpzRestoredRankReadout 0 a
  have mX : Measurable X := by
    change Measurable (fun f : ℕ → C(ℝ,ℝ) ↦ f 0 a+a^2)
    exact ((ContinuousMap.measurable_eval a).comp (measurable_pi_apply (0:ℕ))).add_const _
  have h₁ : π.map (X ∘ Prod.fst) = law := by rw [← Measure.map_map mX measurable_fst,S.map_fst]; exact hμ
  have h₂ : π.map (X ∘ Prod.snd) = law := by rw [← Measure.map_map mX measurable_snd,S.map_snd]; exact hν
  let A : Set ((ℕ → C(ℝ,ℝ)) × (ℕ → C(ℝ,ℝ))) := {z | X z.2 ≤ t}
  let B : Set ((ℕ → C(ℝ,ℝ)) × (ℕ → C(ℝ,ℝ))) := {z | X z.1 ≤ t+d}
  have hSub : ∀ᵐ z ∂π, z ∈ A → z ∈ B ∪ (S.good n)ᶜ := by
    filter_upwards [hPin] with z hz hA
    by_cases hGood : z ∈ S.good n
    · left
      have hh := hz hGood
      change X z.1 ≤ t+d
      change X z.2 ≤ t at hA
      unfold X kpzRestoredRankReadout at *
      linarith only [hh,hA]
    · exact Or.inr hGood
  have hMeasure : π.real A ≤ π.real (B ∪ (S.good n)ᶜ) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSub)
  have hA : π.real A = cdf law t := by
    rw [cdf_eq_real,← h₂,Measure.real,Measure.real,Measure.map_apply (mX.comp measurable_snd) measurableSet_Iic]
    rfl
  have hB : π.real B = cdf law (t+d) := by
    rw [cdf_eq_real,← h₁,Measure.real,Measure.real,Measure.map_apply (mX.comp measurable_fst) measurableSet_Iic]
    rfl
  rw [← hA,← hB]
  exact hMeasure.trans (measureReal_union_le _ _)

/-- Equal restored top marginals prevent either endpoint tolerance from
being bounded away from zero on the negative side. -/
theorem eventually_kpzHardAffineExteriorTaperSequence_endpoint_tolerances_ge
    {J : Type*} {x : J → ℝ} {μ ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (S : KPZHardAffineExteriorTaperSequence x μ ν) {law : Measure ℝ} [IsProbabilityMeasure law]
    (hμ : ∀ a, μ.toMeasure.map (kpzRestoredRankReadout 0 a) = law)
    (hν : ∀ a, ν.toMeasure.map (kpzRestoredRankReadout 0 a) = law) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, -δ ≤ S.pinError n ∧ -δ ≤ S.pinError n+S.slope n*(S.duration n:ℝ) := by
  obtain ⟨t,ht⟩ := exists_cdf_shift_gap law hδ
  have h := S.failure_tendsto.eventually_lt_const (sub_pos.mpr ht)
  filter_upwards [h] with n hn
  have hTest (a d : ℝ)
      (hPin : ∀ᵐ z ∂(S.coupling n).toMeasure, z ∈ S.good n → z.1 0 a ≤ z.2 0 a+d) : -δ ≤ d := by
    by_contra! hd
    have hCDF := cdf_top_le_of_good_endpoint S n a d t (hμ a) (hν a) hPin
    have hMon := monotone_cdf law (show t+d ≤ t-δ by linarith)
    linarith only [hCDF,hMon,hn]
  constructor
  · apply hTest (S.start n)
    filter_upwards [S.taper_on_good n] with z hz hG
    exact (hz hG).1 0
  · apply hTest (S.start n+(S.duration n:ℝ))
    filter_upwards [S.taper_on_good n] with z hz hG
    exact (hz hG).2.1 0

private theorem affineAt_eq_convexCombination {d e u T : ℝ} (hT : T ≠ 0) :
    d+e*u = (1-u/T)*d+(u/T)*(d+e*T) := by field_simp; ring

private theorem affineTaper_small_of_middle {d e u T h w δ : ℝ}
    (hT : 0 < T) (hu₀ : T/4 ≤ u) (hu₁ : u ≤ 3*T/4) (hh : 0 ≤ h) (hw : 1/2 ≤ w)
    (hl : -δ ≤ d) (hr : -δ ≤ d+e*T) (hQuery : d+e*u+h*w ≤ δ) :
    d ≤ 7*δ ∧ d+e*T ≤ 7*δ ∧ h ≤ 4*δ := by
  let v := u/T
  have hv₀ : 1/4 ≤ v := (le_div_iff₀ hT).mpr (by linarith)
  have hv₁ : v ≤ 3/4 := (div_le_iff₀ hT).mpr (by linarith)
  have hAff : d+e*u = (1-v)*d+v*(d+e*T) := affineAt_eq_convexCombination hT.ne'
  have hWeight₀ : 0 ≤ (1-v)*(d+δ) := mul_nonneg (by linarith) (by linarith)
  have hWeight₁ : 0 ≤ v*(d+e*T+δ) := mul_nonneg (by linarith) (by linarith)
  have hWall := mul_le_mul_of_nonneg_left hw hh
  have hLeft := mul_le_mul_of_nonneg_right (show 1/4 ≤ 1-v by linarith) (show 0 ≤ d+δ by linarith)
  have hRight := mul_le_mul_of_nonneg_right hv₀ (show 0 ≤ d+e*T+δ by linarith)
  exact ⟨by nlinarith only [hAff,hLeft,hWeight₁,hQuery,hWall,hh],
    by nlinarith only [hAff,hRight,hWeight₀,hQuery,hWall,hh],
    by nlinarith only [hAff,hWeight₀,hWeight₁,hQuery,hWall]⟩

/-- If a queried time stays in the middle half of the window, matching
top marginals and vanishing query error force the entire affine/tent
tolerance to vanish uniformly, including at the endpoints. -/
theorem eventually_kpzHardAffineExteriorTaperSequence_uniform_tolerance_lt
    {J : Type*} {x : J → ℝ} {μ ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (S : KPZHardAffineExteriorTaperSequence x μ ν) {law : Measure ℝ} [IsProbabilityMeasure law]
    (hμ : ∀ a, μ.toMeasure.map (kpzRestoredRankReadout 0 a) = law)
    (hν : ∀ a, ν.toMeasure.map (kpzRestoredRankReadout 0 a) = law)
    (i : J) (hMiddle : ∀ᶠ n in atTop, (S.duration n:ℝ)/4 ≤ ((S.time n i).val:ℝ) ∧
      ((S.time n i).val:ℝ) ≤ 3*(S.duration n:ℝ)/4) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Iic (S.duration n),
      |S.pinError n+S.slope n*(u.val:ℝ)+S.wallHeight n*brownianBridgeMidpointTent (S.duration n) u.val| < ε := by
  let δ := ε/12
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hMiddle,S.height_error_tendsto.eventually_lt_const hδ,
    eventually_kpzHardAffineExteriorTaperSequence_endpoint_tolerances_ge S hμ hν hδ] with n hMid hE hEnds
  let T := S.duration n
  let d := S.pinError n
  let e := S.slope n
  let h := S.wallHeight n
  let v := (S.time n i).val
  have hT : 0 < (T:ℝ) := S.duration_pos n
  have hh : 0 ≤ h := S.wallHeight_nonneg n
  have hW : 1/2 ≤ brownianBridgeMidpointTent T v := brownianBridgeMidpointTent_ge_half (S.duration_pos n) hMid.1 hMid.2
  have hQuery : d+e*(v:ℝ)+h*brownianBridgeMidpointTent T v ≤ δ := by
    have hq := S.taper_query_le n i
    change d+S.queryError n < δ at hE
    change e*(v:ℝ)+h*brownianBridgeMidpointTent T v ≤ S.queryError n at hq
    linarith only [hq,hE]
  obtain ⟨hl,hr,ht⟩ := affineTaper_small_of_middle hT hMid.1 hMid.2 hh hW hEnds.1 hEnds.2 hQuery
  intro u
  let f : ℝ := (u.val:ℝ)/(T:ℝ)
  have hf₀ : 0 ≤ f := div_nonneg u.val.property hT.le
  have hf₁ : f ≤ 1 := (div_le_one hT).mpr (by exact_mod_cast u.property)
  have hAff : d+e*(u.val:ℝ) = (1-f)*d+f*(d+e*(T:ℝ)) := affineAt_eq_convexCombination hT.ne'
  have hW₀ : 0 ≤ brownianBridgeMidpointTent T u.val := brownianBridgeMidpointTent_nonneg (S.duration_pos n) _
  have hW₁ : brownianBridgeMidpointTent T u.val ≤ 1 := by
    change 2*min (((min u.val T:ℝ≥0):ℝ)/(T:ℝ)) (1-((min u.val T:ℝ≥0):ℝ)/(T:ℝ)) ≤ 1
    rw [min_eq_left (show u.val ≤ T from u.property)]
    by_cases ha : f ≤ 1/2
    · exact (mul_le_mul_of_nonneg_left (min_le_left f (1-f)) (by norm_num : (0:ℝ) ≤ 2)).trans (by linarith)
    · exact (mul_le_mul_of_nonneg_left (min_le_right f (1-f)) (by norm_num : (0:ℝ) ≤ 2)).trans (by linarith)
  change |d+e*(u.val:ℝ)+h*brownianBridgeMidpointTent T u.val| < ε
  rw [abs_lt,hAff]
  have hL₀ := mul_le_mul_of_nonneg_left hEnds.1 (sub_nonneg.mpr hf₁)
  have hL₁ := mul_le_mul_of_nonneg_left hEnds.2 hf₀
  have hU₀ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hf₁)
  have hU₁ := mul_le_mul_of_nonneg_left hr hf₀
  have hWall₀ := mul_nonneg hh hW₀
  have hWall₁ := mul_le_of_le_one_right hh hW₁
  change 0 < δ at hδ
  have heq : ε = 12*δ := by dsimp [δ]; ring
  constructor <;> nlinarith only [hL₀,hL₁,hU₀,hU₁,hWall₀,hWall₁,ht,heq,hδ]

end HalfSpaceKPZ.Polymer
