module

public import HalfSpaceKPZ.Polymer.KPZHardExteriorTaperComparison
public import HalfSpaceKPZ.Polymer.OneSidedQuantileCoupling

/-! # Scalar wall and endpoint obstructions to buffered hard couplings -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Height at one fixed rank and location after restoring the parabola. -/
@[expose] def kpzRestoredRankReadout (r : ℕ) (x : ℝ) (f : ℕ → C(ℝ,ℝ)) := f r x+x^2

private theorem measurable_kpzRestoredRankReadout (r : ℕ) (x : ℝ) : Measurable (kpzRestoredRankReadout r x) := by
  change Measurable (fun f : ℕ → C(ℝ,ℝ) ↦ f r x+x^2)
  exact ((ContinuousMap.measurable_eval x).comp (measurable_pi_apply r)).add_const _

/-- A whole-wall affine taper already requires one-sided stochastic
comparison of the two restored wall heights at each query. The bound
holds even for thresholds that move with the depth. -/
theorem cdf_kpzHardAffineExteriorTaperSequence_wall_le {J : Type*} {x : J → ℝ}
    {μ ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ))} (S : KPZHardAffineExteriorTaperSequence x μ ν)
    (n : ℕ) (i : J) (t : ℝ) :
    cdf (ν.toMeasure.map (kpzRestoredRankReadout (S.depth n+1) (x i))) t ≤
      cdf (μ.toMeasure.map (kpzRestoredRankReadout (S.depth n+1) (x i)))
        (t+(S.pinError n+S.queryError n)) + (S.coupling n).toMeasure.real (S.good n)ᶜ := by
  let X := kpzRestoredRankReadout (S.depth n+1) (x i)
  let F (z : (ℕ → C(ℝ,ℝ)) × (ℕ → C(ℝ,ℝ))) := (X z.1,X z.2)
  let π := (S.coupling n).toMeasure.map F
  let d := S.pinError n+S.queryError n
  let B : Set (ℝ × ℝ) := {z | z.2+d < z.1}
  have mX : Measurable X := measurable_kpzRestoredRankReadout _ _
  have mF : Measurable F := (mX.comp measurable_fst).prodMk (mX.comp measurable_snd)
  have mB : MeasurableSet B := measurableSet_lt (measurable_snd.add_const d) measurable_fst
  have : IsProbabilityMeasure π := (Measure.isProbabilityMeasure_map_iff mF.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.toMeasure.map X) := (Measure.isProbabilityMeasure_map_iff mX.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.toMeasure.map X) := (Measure.isProbabilityMeasure_map_iff mX.aemeasurable).mpr inferInstance
  have h₁ : π.map Prod.fst = μ.toMeasure.map X := by
    unfold π
    rw [Measure.map_map measurable_fst mF]
    change (S.coupling n).toMeasure.map (X ∘ Prod.fst) = _
    rw [← Measure.map_map mX measurable_fst,S.map_fst]
  have h₂ : π.map Prod.snd = ν.toMeasure.map X := by
    unfold π
    rw [Measure.map_map measurable_snd mF]
    change (S.coupling n).toMeasure.map (X ∘ Prod.snd) = _
    rw [← Measure.map_map mX measurable_snd,S.map_snd]
  have hBad : π.real B ≤ (S.coupling n).toMeasure.real (S.good n)ᶜ := by
    unfold π Measure.real
    rw [Measure.map_apply mF mB]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [S.taper_on_good n] with z hz hzB
    intro hGood
    have h := (hz hGood).2.2 (S.time n i)
    rw [S.time_eq] at h
    have hQuery := S.taper_query_le n i
    change X z.2+d < X z.1 at hzB
    unfold X kpzRestoredRankReadout d at hzB
    linarith only [hzB,h,hQuery]
  exact cdf_le_cdf_add_of_oneSidedCoupling π h₁ h₂ d _ hBad t

private theorem affine_taper_endpoint_min_le {d e h u T E : ℝ} (hT : 0 < T) (hu₀ : 0 ≤ u) (hu₁ : u ≤ T)
    (hh : 0 ≤ h) (hE : d+e*u+h ≤ E) : d ≤ E ∨ d+e*T ≤ E := by
  by_contra! hc
  have hPos : 0 < T := hT
  have hu : 0 ≤ T-u := sub_nonneg.mpr hu₁
  have h₁ := mul_nonneg (sub_nonneg.mpr hc.1.le) hu
  have h₂ := mul_nonneg (sub_nonneg.mpr hc.2.le) hu₀
  have h₃ := mul_nonneg hh hPos.le
  have h₄ := mul_nonneg (sub_nonneg.mpr hE) hPos.le
  by_cases hu' : 0 < u
  · have hp := mul_pos (sub_pos.mpr hc.2) hu'
    nlinarith only [h₁,hp,h₃,h₄]
  · have hz : u = 0 := le_antisymm (le_of_not_gt hu') hu₀
    subst u
    linarith only [hc.1,hh,hE]

/-- When the tolerance at an interior query is small, at least one endpoint
also has small tolerance. A coupling that still has positive probability
of a reversed separated top-height pair at each endpoint must fail on a
set of at least that probability. -/
theorem measureReal_kpzHardAffineExteriorTaperSequence_bad_ge_of_endpoint_separation
    {J : Type*} {x : J → ℝ} {μ ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (S : KPZHardAffineExteriorTaperSequence x μ ν) (n : ℕ) (i : J)
    {r s δ : ℝ} (hSmall : S.pinError n+S.queryError n < s-r)
    (hGap : ∀ a ∈ ({S.start n,S.start n+(S.duration n:ℝ)} : Set ℝ),
      δ ≤ (S.coupling n).toMeasure.real {z | s < kpzRestoredRankReadout 0 a z.1 ∧ kpzRestoredRankReadout 0 a z.2 ≤ r}) :
    δ ≤ (S.coupling n).toMeasure.real (S.good n)ᶜ := by
  let π := (S.coupling n).toMeasure
  let E := S.pinError n+S.queryError n
  let u := (S.time n i).val
  have hT : 0 < (S.duration n:ℝ) := S.duration_pos n
  have hu₀ : 0 ≤ (u:ℝ) := u.property
  have hu₁ : (u:ℝ) ≤ (S.duration n:ℝ) := by exact_mod_cast (S.time n i).property
  have hh : 0 ≤ S.wallHeight n*brownianBridgeMidpointTent (S.duration n) u :=
    mul_nonneg (S.wallHeight_nonneg n) (brownianBridgeMidpointTent_nonneg (S.duration_pos n) u)
  have hE : S.pinError n+S.slope n*(u:ℝ)+S.wallHeight n*brownianBridgeMidpointTent (S.duration n) u ≤ E := by
    have h := S.taper_query_le n i
    unfold E
    linarith only [h]
  have hMin := affine_taper_endpoint_min_le hT hu₀ hu₁ hh hE
  have hTest (a e : ℝ) (ha : a ∈ ({S.start n,S.start n+(S.duration n:ℝ)} : Set ℝ))
      (he : e ≤ E)
      (hPin : ∀ᵐ z ∂π, z ∈ S.good n → z.1 0 a ≤ z.2 0 a+e) :
      δ ≤ π.real (S.good n)ᶜ := by
    refine (hGap a ha).trans ?_
    unfold Measure.real
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hPin] with z hz hDel
    intro hGood
    have hD := hz hGood
    change s < z.1 0 a+a^2 ∧ z.2 0 a+a^2 ≤ r at hDel
    exact (not_lt_of_ge he) (by linarith only [hDel.1,hDel.2,hD,hSmall] : E < e)
  rcases hMin with hl | hr
  · refine hTest (S.start n) (S.pinError n) (by simp) hl ?_
    filter_upwards [S.taper_on_good n] with z hz hG
    exact (hz hG).1 0
  · refine hTest (S.start n+(S.duration n:ℝ)) (S.pinError n+S.slope n*(S.duration n:ℝ)) (by simp) hr ?_
    filter_upwards [S.taper_on_good n] with z hz hG
    exact (hz hG).2.1 0

/-- Independent exteriors cannot realize the vanishing-failure taper,
even when their one-point restored top law is shared at every location. -/
theorem no_productCoupling_kpzHardAffineExteriorTaperSequence
    {J : Type*} [Nonempty J] {x : J → ℝ} {μ ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (S : KPZHardAffineExteriorTaperSequence x μ ν)
    (hProd : ∀ n, (S.coupling n).toMeasure = μ.toMeasure.prod ν.toMeasure)
    {r s p q : ℝ} (hrs : r < s) (hp : 0 < p) (hq : 0 < q)
    (hμ : ∀ a : ℝ, p ≤ μ.toMeasure.real {f | s < kpzRestoredRankReadout 0 a f})
    (hν : ∀ a : ℝ, q ≤ ν.toMeasure.real {f | kpzRestoredRankReadout 0 a f ≤ r}) : False := by
  let i : J := Classical.choice inferInstance
  have hδ : 0 < p*q := mul_pos hp hq
  obtain ⟨n,hSmall,hBad⟩ := ((S.height_error_tendsto.eventually_lt_const (sub_pos.mpr hrs)).and
    (S.failure_tendsto.eventually_lt_const hδ)).exists
  have hGap (a : ℝ) : p*q ≤ (S.coupling n).toMeasure.real
      {z | s < kpzRestoredRankReadout 0 a z.1 ∧ kpzRestoredRankReadout 0 a z.2 ≤ r} := by
    rw [hProd]
    change _ ≤ (μ.toMeasure.prod ν.toMeasure).real
      ({f | s < kpzRestoredRankReadout 0 a f} ×ˢ {f | kpzRestoredRankReadout 0 a f ≤ r})
    rw [measureReal_prod_prod]
    exact mul_le_mul (hμ a) (hν a) hq.le ((hp.trans_le (hμ a)).le)
  exact hBad.not_ge (measureReal_kpzHardAffineExteriorTaperSequence_bad_ge_of_endpoint_separation
    S n i hSmall (fun a _ ↦ hGap a))

end HalfSpaceKPZ.Polymer
