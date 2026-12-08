import AggarwalHuang.DysonCoreFarEndpointGeometry
import AggarwalHuang.DysonFiniteDampedPrincipalBound
import AggarwalHuang.DysonPhaseLocalFarPairIntegral
import AggarwalHuang.DysonMorseActualLocalFarPoint
import AggarwalHuang.HalfQuarticMorseStripIntegral
import AggarwalHuang.DysonSmallPhaseUnsquaredPairIntegral
import AggarwalHuang.DysonDampedGraphResiduePhaseKernel
import AggarwalHuang.RationalArmLogCutCancellation
import AggarwalHuang.DysonRadialRemoteEndpointParameter

/-! # Type-II core-far principal bounds on `[-T, -10 * r] × [-r, r]`

This module proves uniform `(Real.log P)^8` bounds for the two left-far Type-II
principal integrals where the core variable sits on `[-r, r]` and the far left
arm sits on `[-T, -10 * r]`:
1. `eventually_dyson_core_far_typeII_undamped_bound` (rational principal arm on `V₀ = Sa[-ra, ra]`
   against `U = Sb[-T, -10 * rb]`),
2. `eventually_dyson_core_far_typeII_damped_bound` (exponential principal arm on `U₀ = Sb[-rb, rb]`
   against `V = Sa[-T, -10 * ra]`).
-/
namespace AggarwalHuang
open Complex Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 5000000

/-! ## Section 1: Generic slice, core-arm transfer, and two-chart separation helpers -/

theorem phasePair_slice_set_integrable_integral_norm_le {S : Set ℝ} {B : ℝ} (F : ℝ × ℝ → ℂ)
    (hI : IntegrableOn F (Ioi (0 : ℝ) ×ˢ S) (volume.prod volume))
    (hB : (∫ p in Ioi (0 : ℝ) ×ˢ S, ‖F p‖ ∂volume.prod volume) ≤ B) :
    IntegrableOn (fun r => ∫ q in Ioi (0 : ℝ), F (q, r)) S volume ∧
      (∫ r in S, ‖∫ q in Ioi (0 : ℝ), F (q, r)‖) ≤ B := by
  let μ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let ν := (volume : Measure ℝ).restrict S
  have hProd : Integrable F (μ.prod ν) := by
    simpa only [μ, ν, IntegrableOn, Measure.prod_restrict] using hI
  have hSlice := hProd.integral_prod_right
  have hNormSlice := hProd.norm.integral_prod_right
  have hBound := integral_mono_ae hSlice.norm hNormSlice
    (ae_of_all ν fun r => norm_integral_le_integral_norm (fun q => F (q, r)))
  rw [← integral_prod_symm (fun p => ‖F p‖) hProd.norm] at hBound
  exact ⟨hSlice, hBound.trans (by simpa only [μ, ν, Measure.prod_restrict] using hB)⟩

theorem fourPhaseSlice_set_integrable_integral_norm_le {S : Set ℝ} {B : ℝ}
    (F₀ F₁ F₂ F₃ : ℝ × ℝ → ℂ)
    (hI₀ : IntegrableOn F₀ (Ioi (0 : ℝ) ×ˢ S) (volume.prod volume))
    (hI₁ : IntegrableOn F₁ (Ioi (0 : ℝ) ×ˢ S) (volume.prod volume))
    (hI₂ : IntegrableOn F₂ (Ioi (0 : ℝ) ×ˢ S) (volume.prod volume))
    (hI₃ : IntegrableOn F₃ (Ioi (0 : ℝ) ×ˢ S) (volume.prod volume))
    (hB₀ : (∫ p in Ioi (0 : ℝ) ×ˢ S, ‖F₀ p‖ ∂volume.prod volume) ≤ B)
    (hB₁ : (∫ p in Ioi (0 : ℝ) ×ˢ S, ‖F₁ p‖ ∂volume.prod volume) ≤ B)
    (hB₂ : (∫ p in Ioi (0 : ℝ) ×ˢ S, ‖F₂ p‖ ∂volume.prod volume) ≤ B)
    (hB₃ : (∫ p in Ioi (0 : ℝ) ×ˢ S, ‖F₃ p‖ ∂volume.prod volume) ≤ B) :
    let H := fun r : ℝ => -(∫ q in Ioi (0 : ℝ), F₀ (q, r)) + (∫ q in Ioi (0 : ℝ), F₁ (q, r)) +
      (∫ q in Ioi (0 : ℝ), F₂ (q, r)) - (∫ q in Ioi (0 : ℝ), F₃ (q, r))
    IntegrableOn H S volume ∧ (∫ r in S, ‖H r‖) ≤ 4 * B := by
  intro H
  let ν := (volume : Measure ℝ).restrict S
  let A₀ := fun r : ℝ => ∫ q in Ioi (0 : ℝ), F₀ (q, r)
  let A₁ := fun r : ℝ => ∫ q in Ioi (0 : ℝ), F₁ (q, r)
  let A₂ := fun r : ℝ => ∫ q in Ioi (0 : ℝ), F₂ (q, r)
  let A₃ := fun r : ℝ => ∫ q in Ioi (0 : ℝ), F₃ (q, r)
  obtain ⟨hA₀, hN₀⟩ := phasePair_slice_set_integrable_integral_norm_le F₀ hI₀ hB₀
  obtain ⟨hA₁, hN₁⟩ := phasePair_slice_set_integrable_integral_norm_le F₁ hI₁ hB₁
  obtain ⟨hA₂, hN₂⟩ := phasePair_slice_set_integrable_integral_norm_le F₂ hI₂ hB₂
  obtain ⟨hA₃, hN₃⟩ := phasePair_slice_set_integrable_integral_norm_le F₃ hI₃ hB₃
  change Integrable A₀ ν at hA₀; change Integrable A₁ ν at hA₁
  change Integrable A₂ ν at hA₂; change Integrable A₃ ν at hA₃
  have hH : Integrable H ν := ((hA₀.neg.add hA₁).add hA₂).sub hA₃
  let M := fun r => ‖A₀ r‖ + ‖A₁ r‖ + ‖A₂ r‖ + ‖A₃ r‖
  have hM : Integrable M ν := ((hA₀.norm.add hA₁.norm).add hA₂.norm).add hA₃.norm
  have hPoint (r : ℝ) : ‖H r‖ ≤ M r := by
    have hTri := (norm_add_le (-A₀ r + A₁ r) (A₂ r)).trans
      (add_le_add_left (norm_add_le (-A₀ r) (A₁ r)) ‖A₂ r‖)
    have hAll := (norm_sub_le (-A₀ r + A₁ r + A₂ r) (A₃ r)).trans (add_le_add_left hTri ‖A₃ r‖)
    simpa only [norm_neg] using hAll
  have hCompare := integral_mono_ae hH.norm hM (ae_of_all ν hPoint)
  have hMI : (∫ r, M r ∂ν) = (∫ r, ‖A₀ r‖ ∂ν) + (∫ r, ‖A₁ r‖ ∂ν) +
      (∫ r, ‖A₂ r‖ ∂ν) + (∫ r, ‖A₃ r‖ ∂ν) := by
    have h01 := integral_add hA₀.norm hA₁.norm
    have h012 := integral_add (hA₀.norm.add hA₁.norm) hA₂.norm
    have h0123 := integral_add ((hA₀.norm.add hA₁.norm).add hA₂.norm) hA₃.norm
    simp only [Pi.add_apply] at h01 h012 h0123
    dsimp only [M]
    rw [h0123, h012, h01]
  refine ⟨hH, hCompare.trans ?_⟩
  rw [hMI]
  change (∫ r, ‖A₀ r‖ ∂ν) ≤ B at hN₀; change (∫ r, ‖A₁ r‖ ∂ν) ≤ B at hN₁
  change (∫ r, ‖A₂ r‖ ∂ν) ≤ B at hN₂; change (∫ r, ‖A₃ r‖ ∂ν) ≤ B at hN₃
  linarith only [hN₀, hN₁, hN₂, hN₃]

private def signedAnnulus (a b : ℝ) (s : Bool) : Set ℝ :=
  if s then Ioo a b else Ioo (-b) (-a)

private theorem measurableSet_signedAnnulus (a b : ℝ) (s : Bool) :
    MeasurableSet (signedAnnulus a b s) := by
  cases s <;> exact measurableSet_Ioo

private theorem image_dysonRadialPhaseParameter_signedAnnulus {κ a b : ℝ}
    (hκ : 0 < κ) (ha : 0 < a) (hab : a ≤ b) (s : Bool) :
    dysonRadialPhaseParameter κ '' signedAnnulus a b s = Ioo (κ * a ^ 2 / 2) (κ * b ^ 2 / 2) := by
  cases s
  · ext q
    simp only [signedAnnulus, Bool.false_eq_true, if_false, mem_image, mem_Ioo, dysonRadialPhaseParameter]
    constructor
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      have ha1 : a < -p := by linarith only [h2]
      have hb1 : -p < b := by linarith only [h1]
      have hsq1 : a ^ 2 < p ^ 2 := by
        simpa only [neg_sq] using (sq_lt_sq₀ ha.le (by linarith only [ha, ha1])).mpr ha1
      have hsq2 : p ^ 2 < b ^ 2 := by
        simpa only [neg_sq] using (sq_lt_sq₀ (by linarith only [ha, ha1]) (ha.le.trans hab)).mpr hb1
      exact ⟨by nlinarith only [hsq1, hκ], by nlinarith only [hsq2, hκ]⟩
    · rintro ⟨h1, h2⟩
      have hq : 0 < q := (by positivity : 0 < κ * a ^ 2 / 2).trans h1
      let p : ℝ := -Real.sqrt (2 * q / κ)
      refine ⟨p, ⟨?_, ?_⟩, ?_⟩
      · have hlt : 2 * q / κ < b ^ 2 := by
          rw [div_lt_iff₀ hκ]; linarith only [h2]
        have hsr : Real.sqrt (2 * q / κ) < b := by
          simpa only [Real.sqrt_sq (ha.le.trans hab)] using Real.sqrt_lt_sqrt (by positivity) hlt
        dsimp only [p]; linarith only [hsr]
      · have hgt : a ^ 2 < 2 * q / κ := by
          rw [lt_div_iff₀ hκ]; linarith only [h1]
        have hsr : a < Real.sqrt (2 * q / κ) := by
          simpa only [Real.sqrt_sq ha.le] using Real.sqrt_lt_sqrt (by positivity) hgt
        dsimp only [p]; linarith only [hsr]
      · dsimp only [p]
        rw [neg_sq, Real.sq_sqrt (by positivity)]
        field_simp [hκ.ne']
  · exact image_dysonRadialPhaseParameter_positive_interval hκ ha hab

private theorem injOn_dysonRadialPhaseParameter_signedAnnulus {κ a b : ℝ}
    (hκ : 0 < κ) (ha : 0 < a) (s : Bool) :
    InjOn (dysonRadialPhaseParameter κ) (signedAnnulus a b s) := by
  intro p₁ hp₁ p₂ hp₂ hEq
  simp only [dysonRadialPhaseParameter] at hEq
  have hsq : p₁ ^ 2 = p₂ ^ 2 := by
    apply (mul_right_inj' hκ.ne').mp
    linarith only [hEq]
  cases s
  · simp only [signedAnnulus, Bool.false_eq_true, if_false, mem_Ioo] at hp₁ hp₂
    have h1 : 0 < -p₁ := by linarith only [hp₁.2, ha]
    have h2 : 0 < -p₂ := by linarith only [hp₂.2, ha]
    have hEqNeg : -p₁ = -p₂ := (sq_eq_sq₀ h1.le h2.le).mp (by simpa only [neg_sq] using hsq)
    linarith only [hEqNeg]
  · simp only [signedAnnulus, if_true, mem_Ioo] at hp₁ hp₂
    have h1 : 0 < p₁ := ha.trans hp₁.1
    have h2 : 0 < p₂ := ha.trans hp₂.1
    exact (sq_eq_sq₀ h1.le h2.le).mp hsq

private theorem integrableOn_Ioi_of_two_pieces {ε B₁ B₂ : ℝ} (hε : 0 < ε) (S : Set ℝ)
    (hSM : MeasurableSet S) (F : ℝ × ℝ → ℂ)
    (h1 : IntegrableOn F (Ioo 0 ε ×ˢ S) (volume.prod volume))
    (h2 : IntegrableOn F (Ioi ε ×ˢ S) (volume.prod volume))
    (hB1 : (∫ p in Ioo 0 ε ×ˢ S, ‖F p‖ ∂volume.prod volume) ≤ B₁)
    (hB2 : (∫ p in Ioi ε ×ˢ S, ‖F p‖ ∂volume.prod volume) ≤ B₂) :
    IntegrableOn F (Ioi (0 : ℝ) ×ˢ S) (volume.prod volume) ∧
      (∫ p in Ioi (0 : ℝ) ×ˢ S, ‖F p‖ ∂volume.prod volume) ≤ B₁ + B₂ := by
  have hU : IntegrableOn F ((Ioo 0 ε ∪ Ioi ε) ×ˢ S) (volume.prod volume) := by
    rw [union_prod]
    exact h1.union h2
  have hDiff : (Ioi (0 : ℝ) ×ˢ S) \ ((Ioo 0 ε ∪ Ioi ε) ×ˢ S) ⊆ ({ε} : Set ℝ) ×ˢ univ := by
    rintro ⟨q, r⟩ ⟨⟨hq0, hr⟩, hNot⟩
    refine ⟨?_, trivial⟩
    simp only [mem_singleton_iff]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hNot ⟨Or.inl ⟨hq0, hlt⟩, hr⟩
    · exact hNot ⟨Or.inr hgt, hr⟩
  have hNull : (volume.prod volume) ((Ioi (0 : ℝ) ×ˢ S) \ ((Ioo 0 ε ∪ Ioi ε) ×ˢ S)) = 0 := by
    refine measure_mono_null hDiff ?_
    rw [Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hAE : (Ioi (0 : ℝ) ×ˢ S : Set (ℝ × ℝ)) =ᵐ[volume.prod volume] (Ioo 0 ε ∪ Ioi ε) ×ˢ S := by
    apply ae_eq_set.mpr
    refine ⟨hNull, ?_⟩
    have hSub : ((Ioo 0 ε ∪ Ioi ε) ×ˢ S) \ (Ioi (0 : ℝ) ×ˢ S) = ∅ := by
      ext ⟨q, r⟩
      simp only [mem_diff, mem_prod, mem_union, mem_Ioo, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hq | hq, hr⟩ h0
      · exact h0 hq.1 hr
      · exact h0 (hε.trans hq) hr
    rw [hSub, measure_empty]
  have hRes : (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ S) =
      (volume.prod volume).restrict ((Ioo 0 ε ∪ Ioi ε) ×ˢ S) := Measure.restrict_congr_set hAE
  have hI : IntegrableOn F (Ioi (0 : ℝ) ×ˢ S) (volume.prod volume) := by
    unfold IntegrableOn; rw [hRes]; exact hU
  have hDisj : Disjoint (Ioo 0 ε ×ˢ S) (Ioi ε ×ˢ S) := by
    rw [Set.disjoint_left]
    rintro ⟨q, r⟩ h1 h2
    exact not_lt_of_ge h1.1.2.le h2.1
  have hInt : (∫ p in Ioi (0 : ℝ) ×ˢ S, ‖F p‖ ∂volume.prod volume) ≤ B₁ + B₂ := by
    rw [hRes, union_prod, setIntegral_union hDisj (measurableSet_Ioi.prod hSM) h1.norm h2.norm]
    linarith only [hB1, hB2]
  exact ⟨hI, hInt⟩

private theorem integrableOn_Ioi_of_three_pieces {ε₁ ε₂ B₁ B₂ B₃ : ℝ}
    (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ < ε₂) (S : Set ℝ) (hSM : MeasurableSet S) (F : ℝ × ℝ → ℂ)
    (h1 : IntegrableOn F (Ioo 0 ε₁ ×ˢ S) (volume.prod volume))
    (h2 : IntegrableOn F (Ioo ε₁ ε₂ ×ˢ S) (volume.prod volume))
    (h3 : IntegrableOn F (Ioi ε₂ ×ˢ S) (volume.prod volume))
    (hB1 : (∫ p in Ioo 0 ε₁ ×ˢ S, ‖F p‖ ∂volume.prod volume) ≤ B₁)
    (hB2 : (∫ p in Ioo ε₁ ε₂ ×ˢ S, ‖F p‖ ∂volume.prod volume) ≤ B₂)
    (hB3 : (∫ p in Ioi ε₂ ×ˢ S, ‖F p‖ ∂volume.prod volume) ≤ B₃) :
    IntegrableOn F (Ioi (0 : ℝ) ×ˢ S) (volume.prod volume) ∧
      (∫ p in Ioi (0 : ℝ) ×ˢ S, ‖F p‖ ∂volume.prod volume) ≤ B₁ + B₂ + B₃ := by
  have h12 : IntegrableOn F (Ioo 0 ε₂ ×ˢ S) (volume.prod volume) ∧
      (∫ p in Ioo 0 ε₂ ×ˢ S, ‖F p‖ ∂volume.prod volume) ≤ B₁ + B₂ := by
    have hU : IntegrableOn F ((Ioo 0 ε₁ ∪ Ioo ε₁ ε₂) ×ˢ S) (volume.prod volume) := by
      rw [union_prod]; exact h1.union h2
    have hDiff : (Ioo 0 ε₂ ×ˢ S) \ ((Ioo 0 ε₁ ∪ Ioo ε₁ ε₂) ×ˢ S) ⊆ ({ε₁} : Set ℝ) ×ˢ univ := by
      rintro ⟨q, r⟩ ⟨⟨⟨hq0, hq2⟩, hr⟩, hNot⟩
      refine ⟨?_, trivial⟩
      simp only [mem_singleton_iff]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hNot ⟨Or.inl ⟨hq0, hlt⟩, hr⟩
      · exact hNot ⟨Or.inr ⟨hgt, hq2⟩, hr⟩
    have hNull : (volume.prod volume) ((Ioo 0 ε₂ ×ˢ S) \ ((Ioo 0 ε₁ ∪ Ioo ε₁ ε₂) ×ˢ S)) = 0 :=
      measure_mono_null hDiff (by rw [Measure.prod_prod, Real.volume_singleton, zero_mul])
    have hAE : (Ioo 0 ε₂ ×ˢ S : Set (ℝ × ℝ)) =ᵐ[volume.prod volume] (Ioo 0 ε₁ ∪ Ioo ε₁ ε₂) ×ˢ S := by
      apply ae_eq_set.mpr
      refine ⟨hNull, ?_⟩
      have hSub : ((Ioo 0 ε₁ ∪ Ioo ε₁ ε₂) ×ˢ S) \ (Ioo 0 ε₂ ×ˢ S) = ∅ := by
        ext ⟨q, r⟩
        simp only [mem_diff, mem_prod, mem_union, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
        rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hr⟩ h0
        · exact h0 ⟨h1, h2.trans hε₁₂⟩ hr
        · exact h0 ⟨hε₁.trans h1, h2⟩ hr
      rw [hSub, measure_empty]
    have hRes : (volume.prod volume).restrict (Ioo 0 ε₂ ×ˢ S) =
        (volume.prod volume).restrict ((Ioo 0 ε₁ ∪ Ioo ε₁ ε₂) ×ˢ S) := Measure.restrict_congr_set hAE
    have hDisj : Disjoint (Ioo 0 ε₁ ×ˢ S) (Ioo ε₁ ε₂ ×ˢ S) := by
      rw [Set.disjoint_left]; rintro ⟨q, r⟩ h1 h2; exact not_lt_of_ge h1.1.2.le h2.1.1
    refine ⟨by unfold IntegrableOn; rw [hRes]; exact hU, ?_⟩
    rw [hRes, union_prod, setIntegral_union hDisj (measurableSet_Ioo.prod hSM) h1.norm h2.norm]
    linarith only [hB1, hB2]
  exact integrableOn_Ioi_of_two_pieces (hε₁.trans hε₁₂) S hSM F h12.1 h3 h12.2 hB3

/-- Two-chart Morse separation between an annulus descent point (`ra ≤ |p₁| ≤ 10 * ra`)
and a core ascent point (`|p₂| ≤ ra`). -/
theorem dyson_morse_two_chart_annulus_core_separation {m : ℕ}
    (x : Fin (m + 1) → ℝ) {t u₁ v₁ u₂ v₂ ra p₁ p₂ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source = Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁ / 400))
    (hSrc₂ : G₂.source = Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂ / 400))
    (hTarget₁ : Metric.closedBall 0 (v₁ / 1600) ⊆ G₁.target)
    (hTarget₂ : Metric.closedBall 0 (v₂ / 1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖ = 1) (hNear : ‖e - d‖ ≤ (1 / 7 : ℝ)) (he : ‖e‖ ≤ (8 / 7 : ℝ))
    (hra : 0 < ra) (hSmall₁ : 10 * ra ≤ v₁ / 6400) (hSmall₂ : 10 * ra ≤ v₂ / 6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁‖ ≤ ra / 100)
    (hp₁Lo : ra ≤ |p₁|) (hp₁Hi : |p₁| ≤ 10 * ra) (hp₂ : |p₂| ≤ ra) :
    ra / 3 ≤ ‖dysonMorseRay G₁ d p₁ - dysonMorseRay G₂ (I * e) p₂‖ := by
  let s₁ := stieltjesSpectralPoint u₁ v₁
  let s₂ := stieltjesSpectralPoint u₂ v₂
  let w := dysonMorseRay G₁ d p₁
  let z₁ := dysonMorseRay G₁ (I * d) p₂
  let z₂ := dysonMorseRay G₂ (I * e) p₂
  have hdU : ‖d‖ ≤ (8 / 7 : ℝ) := by rw [hd]; norm_num
  have hIdU : ‖I * d‖ ≤ (8 / 7 : ℝ) := by simpa only [norm_mul, norm_I, one_mul] using hdU
  have hIeU : ‖I * e‖ ≤ (8 / 7 : ℝ) := by simpa only [norm_mul, norm_I, one_mul] using he
  have hPerp := dysonMorseRay_perpendicular_points_control x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁
    (by rw [hd]; norm_num) hdU hSmall₁ hp₁Hi (hp₂.trans (by linarith only [hra]))
  have hwz₁ : ra / 2 ≤ ‖w - z₁‖ := by linarith only [hPerp.1, hp₁Lo]
  have hPt₁ := dysonMorseRay_point_data x hv₁ G₁ hG₁ hSrc₁ hTarget₁ hIdU hSmall₁
    (hp₂.trans (by linarith only [hra]))
  have hPt₂ := dysonMorseRay_point_data x hv₂ G₂ hG₂ hSrc₂ hTarget₂ hIeU hSmall₂
    (hp₂.trans (by linarith only [hra]))
  have hP₁ := dysonSaddleMorseCoordinate_properties x ht hv₁ hMass₁
  have hP₂ := dysonSaddleMorseCoordinate_properties x ht hv₂ hMass₂
  have hz₁Ball100 : z₁ ∈ Metric.ball ((u₁ : ℂ) + (v₁ : ℂ) * I) (v₁ / 100) := by
    have h := hPt₁.2.1; rw [Metric.mem_ball] at h ⊢; linarith only [h, hv₁]
  have hz₂Ball100 : z₂ ∈ Metric.ball ((u₂ : ℂ) + (v₂ : ℂ) * I) (v₂ / 100) := by
    have h := hPt₂.2.1; rw [Metric.mem_ball] at h ⊢; linarith only [h, hv₂]
  have hSharp₁ := dysonSaddleMorseCoordinate_sub_norm_sharp_lower x ht hv₁ hMass₁
    (Metric.mem_ball_self (by positivity)) hPt₁.2.1
  have hSharp₂ := dysonSaddleMorseCoordinate_sub_norm_sharp_lower x ht hv₂ hMass₂
    (Metric.mem_ball_self (by positivity)) hPt₂.2.1
  rw [hPt₁.2.2, hP₁.2.1, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_mul, Complex.norm_I, one_mul, hd, mul_one] at hSharp₁
  rw [hPt₂.2.2, hP₂.2.1, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_mul, Complex.norm_I, one_mul] at hSharp₂
  have hNorm₁ : ‖z₁ - s₁‖ ≤ 2 * ra := by
    dsimp only [z₁, s₁, stieltjesSpectralPoint]; linarith only [hSharp₁, hp₂, hra]
  have hNorm₂ : ‖z₂ - s₂‖ ≤ 2 * ra := by
    have h := mul_le_mul hp₂ he (norm_nonneg e) hra.le
    dsimp only [z₂, s₂, stieltjesSpectralPoint]; linarith only [hSharp₂, h, hra]
  have hErr₁ : ‖dysonSaddleMorseCoordinate x t u₁ v₁ z₁ - (z₁ - s₁)‖ ≤ ra / 2000 := by
    have h := hP₁.2.2.2 z₁ hz₁Ball100
    have hSq : ‖z₁ - s₁‖ ^ 2 ≤ (2 * ra) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNorm₁ 2
    have h1 := h.trans (mul_le_mul_of_nonneg_left hSq (by positivity : 0 ≤ 6 / v₁))
    rw [show 6 / v₁ * (2 * ra) ^ 2 = 24 * ra ^ 2 / v₁ by ring] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ hv₁]
    nlinarith only [hSmall₁, hra]
  have hErr₂ : ‖dysonSaddleMorseCoordinate x t u₂ v₂ z₂ - (z₂ - s₂)‖ ≤ ra / 2000 := by
    have h := hP₂.2.2.2 z₂ hz₂Ball100
    have hSq : ‖z₂ - s₂‖ ^ 2 ≤ (2 * ra) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNorm₂ 2
    have h1 := h.trans (mul_le_mul_of_nonneg_left hSq (by positivity : 0 ≤ 6 / v₂))
    rw [show 6 / v₂ * (2 * ra) ^ 2 = 24 * ra ^ 2 / v₂ by ring] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ hv₂]
    nlinarith only [hSmall₂, hra]
  have hDiffId : z₂ - z₁ =
      -(dysonSaddleMorseCoordinate x t u₂ v₂ z₂ - (z₂ - s₂)) +
      (dysonSaddleMorseCoordinate x t u₁ v₁ z₁ - (z₁ - s₁)) +
      (s₂ - s₁) + (p₂ : ℂ) * I * (e - d) := by
    rw [hPt₁.2.2, hPt₂.2.2]; ring
  have hZDiff : ‖z₂ - z₁‖ ≤ ra / 6 := by
    rw [hDiffId]
    have hT1 := norm_add_le (-(dysonSaddleMorseCoordinate x t u₂ v₂ z₂ - (z₂ - s₂)) +
      (dysonSaddleMorseCoordinate x t u₁ v₁ z₁ - (z₁ - s₁)) + (s₂ - s₁)) ((p₂ : ℂ) * I * (e - d))
    have hT2 := norm_add_le (-(dysonSaddleMorseCoordinate x t u₂ v₂ z₂ - (z₂ - s₂)) +
      (dysonSaddleMorseCoordinate x t u₁ v₁ z₁ - (z₁ - s₁))) (s₂ - s₁)
    have hT3 := norm_add_le (-(dysonSaddleMorseCoordinate x t u₂ v₂ z₂ - (z₂ - s₂)))
      (dysonSaddleMorseCoordinate x t u₁ v₁ z₁ - (z₁ - s₁))
    rw [norm_neg] at hT3
    have hLast : ‖(p₂ : ℂ) * I * (e - d)‖ ≤ ra / 7 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      have h := mul_le_mul hp₂ hNear (norm_nonneg _) hra.le
      linarith only [h]
    linarith only [hT1, hT2, hT3, hErr₁, hErr₂, hCenters, hLast, hra]
  have hTri : ‖w - z₁‖ ≤ ‖w - z₂‖ + ‖z₂ - z₁‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (w - z₂) (z₂ - z₁)
  linarith only [hwz₁, hZDiff, hTri]

/-- Transfer a strongly measurable phase-slice `L¹` bound on `Ioo 0 ε` to the positive radial
core half-arm `Ioo 0 r`. -/
theorem dyson_positive_core_arm_transfer_of_slice {m : ℕ}
    (x : Fin (m + 1) → ℝ) {t u v r ε B : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hUpper : ∀ p, 0 < (S p).im)
    (hPhase : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u v) x (S p) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v) +
        ((‖dysonSaddleHessian x u v‖ * p ^ 2 / 2 : ℝ) : ℂ))
    (hr : 0 < r) (hScale : ‖dysonSaddleHessian x u v‖ * r ^ 2 / 2 = ε)
    (f : Bool) (G : ℂ → ℂ) (H_slice : ℝ → ℂ)
    (hHMeas : StronglyMeasurable H_slice)
    (hHI : IntegrableOn H_slice (Ioo 0 ε) volume)
    (hHB : (∫ q in Ioo 0 ε, ‖H_slice q‖) ≤ B)
    (hAE : ∀ᵐ p ∂(volume : Measure ℝ).restrict (Ioo 0 r),
      dysonConjugateIf f (deriv S p) * G (dysonConjugateIf f (S p)) =
        ((‖dysonSaddleHessian x u v‖ * p : ℝ) : ℂ) *
          H_slice (dysonRadialPhaseParameter ‖dysonSaddleHessian x u v‖ p)) :
    IntegrableOn (fun p => dysonConjugateIf f (deriv S p) * G (dysonConjugateIf f (S p)))
      (Ioo 0 r) volume ∧
    (∫ p in Ioo 0 r, ‖dysonConjugateIf f (deriv S p) * G (dysonConjugateIf f (S p))‖) ≤ B := by
  let κ := ‖dysonSaddleHessian x u v‖
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  let φ := dysonRadialPhaseParameter κ
  let g := fun p : ℝ => dysonConjugateIf f (deriv S p) * G (dysonConjugateIf f (S p))
  let h := fun p : ℝ => ((κ * p : ℝ) : ℂ) * H_slice (φ p)
  have hφCont : Continuous φ := by unfold φ dysonRadialPhaseParameter; fun_prop
  have hhMeas : StronglyMeasurable h :=
    (Continuous.stronglyMeasurable (by fun_prop)).mul (hHMeas.comp_measurable hφCont.measurable)
  have hgMeas : AEStronglyMeasurable g ((volume : Measure ℝ).restrict (Ioo 0 r)) :=
    hhMeas.aestronglyMeasurable.congr (hAE.mono fun _ hp => hp.symm)
  have hImg : φ '' Ioo 0 r = Ioo 0 ε := by
    rw [← hScale]
    simpa only [morseSignedOpenInterval, if_true] using image_dysonRadialPhaseParameter_signed hκ hr true
  have hInj : InjOn φ (Ioo 0 r) :=
    injOn_dysonRadialPhaseParameter_signed (R := r) hκ true
  have hDeriv (p : ℝ) (_ : p ∈ Ioo 0 r) : HasDerivWithinAt φ (κ * p) (Ioo 0 r) p :=
    (hasDerivAt_dysonRadialPhaseParameter κ p).hasDerivWithinAt
  have hLintEq : ∫⁻ p in Ioo 0 r, ‖g p‖ₑ = ∫⁻ q in Ioo 0 ε, ‖H_slice q‖ₑ := by
    have h1 : ∫⁻ p in Ioo 0 r, ‖g p‖ₑ = ∫⁻ p in Ioo 0 r, ENNReal.ofReal |κ * p| * ‖H_slice (φ p)‖ₑ := by
      apply lintegral_congr_ae
      filter_upwards [hAE] with p hp
      dsimp only [g, φ]
      rw [hp, enorm_mul, ← ofReal_norm_eq_enorm (((κ * p : ℝ) : ℂ)), Complex.norm_real, Real.norm_eq_abs]
    rw [h1, ← hImg]
    exact (lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hDeriv hInj
      (fun q => ‖H_slice q‖ₑ)).symm
  have hgInt : IntegrableOn g (Ioo 0 r) volume := by
    refine ⟨hgMeas, ?_⟩
    show ∫⁻ p in Ioo 0 r, ‖g p‖ₑ < ⊤
    rw [hLintEq]
    exact hHI.2
  have hIntEq : (∫ p in Ioo 0 r, ‖g p‖) = ∫ q in Ioo 0 ε, ‖H_slice q‖ := by
    have h1 : (∫ p in Ioo 0 r, ‖g p‖) = ∫ p in Ioo 0 r, |κ * p| • ‖H_slice (φ p)‖ := by
      apply integral_congr_ae
      filter_upwards [hAE] with p hp
      dsimp only [g, φ]
      rw [hp, norm_mul, Complex.norm_real, Real.norm_eq_abs, smul_eq_mul]
    rw [h1, ← hImg]
    exact (integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hDeriv hInj
      (fun q => ‖H_slice q‖)).symm
  exact ⟨hgInt, hIntEq.le.trans hHB⟩

/-- Combine `Ioo (-r) 0` and `Ioo 0 r` integrability and `L¹` bounds into a contour integral bound
on `c1DysonContourArc S (-r) r`. -/
theorem dyson_full_core_integral_bound_of_halves {r B₁ B₂ : ℝ} (hr : 0 < r)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (f : Bool) (G : ℂ → ℂ)
    (hPos : IntegrableOn (fun p => dysonConjugateIf f (deriv S p) * G (dysonConjugateIf f (S p)))
      (Ioo 0 r) volume ∧
      (∫ p in Ioo 0 r, ‖dysonConjugateIf f (deriv S p) * G (dysonConjugateIf f (S p))‖) ≤ B₁)
    (hNeg : IntegrableOn (fun p => dysonConjugateIf f (deriv (fun s => S (-s)) p) *
      G (dysonConjugateIf f (S (-p)))) (Ioo 0 r) volume ∧
      (∫ p in Ioo 0 r, ‖dysonConjugateIf f (deriv (fun s => S (-s)) p) *
        G (dysonConjugateIf f (S (-p)))‖) ≤ B₂) :
    let V := c1DysonContourArc S hDiff hDeriv (-r) r
    IntervalIntegrable (fun p => (if f then V.conjugate else V).velocity p *
      G ((if f then V.conjugate else V).path p)) volume (-r) r ∧
    ‖(if f then V.conjugate else V).integral G‖ ≤ B₁ + B₂ := by
  intro V
  let g := fun p : ℝ => dysonConjugateIf f (deriv S p) * G (dysonConjugateIf f (S p))
  have hNegDeriv (p : ℝ) : deriv (fun s => S (-s)) p = -deriv S (-p) := by
    have h1 := (hDiff (-p)).hasDerivAt.scomp p (hasDerivAt_neg p)
    simpa only [neg_one_smul, Function.comp_def] using h1.deriv
  have hNegComp : IntegrableOn (fun p => g (-p)) (Ioo 0 r) volume ∧
      (∫ p in Ioo 0 r, ‖g (-p)‖) ≤ B₂ := by
    have hEq (p : ℝ) : g (-p) = -(dysonConjugateIf f (deriv (fun s => S (-s)) p) *
        G (dysonConjugateIf f (S (-p)))) := by
      dsimp only [g]; rw [hNegDeriv p]
      cases f <;> simp only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true, map_neg] <;> ring
    refine ⟨hNeg.1.neg.congr (ae_of_all _ fun p => (hEq p).symm), ?_⟩
    have hNEq : (∫ p in Ioo 0 r, ‖g (-p)‖) = ∫ p in Ioo 0 r,
        ‖dysonConjugateIf f (deriv (fun s => S (-s)) p) * G (dysonConjugateIf f (S (-p)))‖ :=
      setIntegral_congr_fun measurableSet_Ioo fun p _ => by rw [hEq p, norm_neg]
    exact hNEq.le.trans hNeg.2
  have hLeft : IntegrableOn g (Ioo (-r) 0) volume ∧ (∫ p in Ioo (-r) 0, ‖g p‖) ≤ B₂ := by
    have hImg : (fun p : ℝ => -p) '' Ioo 0 r = Ioo (-r) 0 := by
      ext q; simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨p, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith only [h2], by linarith only [h1]⟩
      · rintro ⟨h1, h2⟩; exact ⟨-q, ⟨by linarith only [h2], by linarith only [h1]⟩, neg_neg q⟩
    have hI : IntegrableOn g (Ioo (-r) 0) volume := by
      have h1 : IntegrableOn (fun p : ℝ => g (-p)) (Ioo 0 r) volume := hNegComp.1
      rw [← hImg]
      exact (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        (fun p _ => (hasDerivAt_neg p).hasDerivWithinAt) (neg_injective.injOn) g).mpr
        (by simpa only [abs_neg, abs_one, one_smul] using h1)
    have hB : (∫ p in Ioo (-r) 0, ‖g p‖) = ∫ p in Ioo 0 r, ‖g (-p)‖ := by
      rw [← hImg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun p _ => (hasDerivAt_neg p).hasDerivWithinAt) (neg_injective.injOn)]
      simp only [abs_neg, abs_one, one_smul]
    exact ⟨hI, hB.le.trans hNegComp.2⟩
  have hAE : (Ioc (-r) r : Set ℝ) =ᵐ[volume] (Ioo (-r) 0 ∪ Ioo 0 r : Set ℝ) := by
    apply ae_eq_set.mpr
    constructor
    · refine measure_mono_null (t := ({0, r} : Set ℝ)) ?_
        (Set.Countable.measure_zero (by simp) volume)
      intro p ⟨⟨h1, h2⟩, hNot⟩
      simp only [mem_insert_iff, mem_singleton_iff]
      by_contra hne; push_neg at hne
      rcases lt_or_gt_of_ne hne.1 with hlt | hgt
      · exact hNot (Or.inl ⟨h1, hlt⟩)
      · exact hNot (Or.inr ⟨hgt, lt_of_le_of_ne h2 hne.2⟩)
    · have hSub : (Ioo (-r) 0 ∪ Ioo 0 r) \ Ioc (-r) r = ∅ := by
        ext p; simp only [mem_diff, mem_union, mem_Ioo, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) h0
        · exact h0 h1 (h2.le.trans hr.le)
        · exact h0 ((by linarith only [hr] : -r < 0).trans h1) h2.le
      rw [hSub, measure_empty]
  have hRes : (volume : Measure ℝ).restrict (Ioc (-r) r) =
      (volume : Measure ℝ).restrict (Ioo (-r) 0 ∪ Ioo 0 r) := Measure.restrict_congr_set hAE
  have hIoc : IntegrableOn g (Ioc (-r) r) volume := by
    unfold IntegrableOn; rw [hRes]; exact hLeft.1.union hPos.1
  have hEqF (p : ℝ) : (if f then V.conjugate else V).velocity p *
      G ((if f then V.conjugate else V).path p) = g p := by
    cases f <;> rfl
  have hII : IntervalIntegrable (fun p => (if f then V.conjugate else V).velocity p *
      G ((if f then V.conjugate else V).path p)) volume (-r) r := by
    simp_rw [hEqF]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith only [hr])).mpr hIoc
  refine ⟨hII, ?_⟩
  unfold DysonContourArc.integral
  rw [intervalIntegral.integral_of_le (by linarith only [hr])]
  simp_rw [hEqF]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hDisj : Disjoint (Ioo (-r) 0) (Ioo 0 r) := by
    rw [Set.disjoint_left]; intro p h1 h2; exact not_lt_of_ge h1.2.le h2.1
  rw [hRes, setIntegral_union hDisj measurableSet_Ioo hLeft.1.norm hPos.1.norm]
  linarith only [hPos.2, hLeft.2]

theorem nativePrincipalRationalGraphArm_eq_cutoff_sub {m : ℕ}
    {x : Fin (m + 1) → ℝ} {t u₁ v₁ l u : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (U : DysonContourArc l u) (v : ℂ)
    (hAvoidV : (D.graph.path v.im).re ≠ v.re)
    (hAvoidL : (D.graph.path (U.path l).im).re ≠ (U.path l).re)
    (hAvoidU : (D.graph.path (U.path u).im).re ≠ (U.path u).re) :
    let a := dysonGraphEdge t x u₁ v₁
    nativePrincipalRationalGraphArm x t a D.graph U v =
      dysonUndampedPrincipalCutoffTransform x t a D.graph (U.path u) v -
        dysonUndampedPrincipalCutoffTransform x t a D.graph (U.path l) v := by
  intro a
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  have hBare : Integrable (fun y => D.graph.velocity y * (F (D.graph.path y) / (D.graph.path y - v) ^ 2)) :=
    D.graph.integrable_gaussian_div_pole D.bounded_re D.velocity_measurable D.velocity_bound
      (dysonStartingPolynomial x) ht a v hAvoidV 2
  have hCutInt (z₀ : ℂ) (hAz : (D.graph.path z₀.im).re ≠ z₀.re) :
      Integrable (fun y => -D.graph.velocity y * F (D.graph.path y) / (D.graph.path y - v) ^ 2 *
        rationalArmLogCut (D.graph.path y) v z₀) := by
    obtain ⟨M, _, hMB⟩ := norm_reflected_log_diff_bounded_on_verticalGraph D.graph
      D.bounded_re D.reflection hAz
    let M_all := M + ‖Complex.log (v - z₀) - Complex.log (v - conj z₀)‖
    have hM : AEStronglyMeasurable (fun y => -D.graph.velocity y * F (D.graph.path y) /
        (D.graph.path y - v) ^ 2 * rationalArmLogCut (D.graph.path y) v z₀) volume := by
      have hC : Measurable (fun w : ℂ => rationalArmLogCut w v z₀) := by unfold rationalArmLogCut; fun_prop
      exact (hBare.aestronglyMeasurable.mul (hC.comp D.graph.continuous_path.measurable).aestronglyMeasurable).neg.congr
        (ae_of_all _ fun y => by simp only [Pi.neg_apply, Pi.mul_apply, Function.comp_apply]; ring)
    apply (hBare.norm.const_mul M_all).mono' hM
    exact ae_of_all _ fun y => by
      have hC : ‖rationalArmLogCut (D.graph.path y) v z₀‖ ≤ M_all := by
        rw [show rationalArmLogCut (D.graph.path y) v z₀ =
          (Complex.log (D.graph.path y - z₀) - Complex.log (D.graph.path y - conj z₀)) -
            (Complex.log (v - z₀) - Complex.log (v - conj z₀)) by unfold rationalArmLogCut; ring]
        exact (norm_sub_le _ _).trans (add_le_add_left (hMB y) _)
      have h := mul_le_mul_of_nonneg_left hC
        (norm_nonneg (D.graph.velocity y * (F (D.graph.path y) / (D.graph.path y - v) ^ 2)))
      have hEq : -D.graph.velocity y * F (D.graph.path y) / (D.graph.path y - v) ^ 2 *
          rationalArmLogCut (D.graph.path y) v z₀ =
          -(D.graph.velocity y * (F (D.graph.path y) / (D.graph.path y - v) ^ 2) *
            rationalArmLogCut (D.graph.path y) v z₀) := by ring
      rw [hEq, norm_neg, norm_mul, mul_comm M_all]; exact h
  unfold nativePrincipalRationalGraphArm dysonUndampedPrincipalCutoffTransform
  dsimp only
  have hSub : (∫ y, -D.graph.velocity y * F (D.graph.path y) / (D.graph.path y - v) ^ 2 *
      (rationalArmLogCut (D.graph.path y) v (U.path u) - rationalArmLogCut (D.graph.path y) v (U.path l))) =
      (∫ y, -D.graph.velocity y * F (D.graph.path y) / (D.graph.path y - v) ^ 2 *
        rationalArmLogCut (D.graph.path y) v (U.path u)) -
      (∫ y, -D.graph.velocity y * F (D.graph.path y) / (D.graph.path y - v) ^ 2 *
        rationalArmLogCut (D.graph.path y) v (U.path l)) := by
    rw [← integral_sub (hCutInt (U.path u) hAvoidU) (hCutInt (U.path l) hAvoidL)]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  change (F v)⁻¹ * _ = _
  rw [hSub, mul_sub]

theorem nativePrincipalExponentialGraphArm_eq_cutoff_sub {m : ℕ}
    {x : Fin (m + 1) → ℝ} {t u₁ v₁ b l u : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (hOrder : b < dysonGraphEdge t x u₁ v₁)
    (U : DysonContourArc l u) (v : ℂ)
    (hvNodes : ∀ i, v ≠ (x i : ℂ))
    (hAvoidV : (D.graph.path v.im).re ≠ v.re)
    (hAvoidL : (D.graph.path (U.path l).im).re ≠ (U.path l).re)
    (hAvoidU : (D.graph.path (U.path u).im).re ≠ (U.path u).re) :
    let a := dysonGraphEdge t x u₁ v₁
    nativePrincipalExponentialGraphArm x t a b D.graph U v =
      dysonDampedPrincipalCutoffTransform x t a b D.graph (U.path u) v -
        dysonDampedPrincipalCutoffTransform x t a b D.graph (U.path l) v := by
  intro a
  let δ := (a - b) / t
  let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  have hIU : Integrable (fun y => -D.graph.velocity y * Fa (D.graph.path y) / (D.graph.path y - v) ^ 2 *
      exponentialArmLogCut δ (D.graph.path y) v (U.path u)) :=
    (D.integrable_damped_exponentialArmLogCut_on_graph hOrder (U.path u) v hvNodes hAvoidV hAvoidU).congr
      (ae_of_all _ fun y => by ring)
  have hIL : Integrable (fun y => -D.graph.velocity y * Fa (D.graph.path y) / (D.graph.path y - v) ^ 2 *
      exponentialArmLogCut δ (D.graph.path y) v (U.path l)) :=
    (D.integrable_damped_exponentialArmLogCut_on_graph hOrder (U.path l) v hvNodes hAvoidV hAvoidL).congr
      (ae_of_all _ fun y => by ring)
  unfold nativePrincipalExponentialGraphArm dysonDampedPrincipalCutoffTransform
  dsimp only
  have hSub : (∫ y, -D.graph.velocity y * Fa (D.graph.path y) / (D.graph.path y - v) ^ 2 *
      (exponentialArmLogCut δ (D.graph.path y) v (U.path u) -
        exponentialArmLogCut δ (D.graph.path y) v (U.path l))) =
      (∫ y, -D.graph.velocity y * Fa (D.graph.path y) / (D.graph.path y - v) ^ 2 *
        exponentialArmLogCut δ (D.graph.path y) v (U.path u)) -
      (∫ y, -D.graph.velocity y * Fa (D.graph.path y) / (D.graph.path y - v) ^ 2 *
        exponentialArmLogCut δ (D.graph.path y) v (U.path l)) := by
    rw [← integral_sub hIU hIL]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  change Complex.exp (-((δ * (a + b) / 2 : ℝ) : ℂ)) *
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b v)⁻¹ * _ = _
  rw [hSub, mul_sub]

/-! ## Section 2: Shared far-descent × core-ascent strip bounds (`Ioi (100 * ε) ×ˢ Ioo 0 ε`) -/

private theorem dyson_undamped_core_far_strip_of_cut_bound {m : ℕ}
    (x : Fin (m + 1) → ℝ) {t u₁ v₁ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (k₁ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P)
    (W Z : C(Ioi (0 : ℝ), ℂ)) (hWUpper : ∀ q, 0 < (W q).im) (hZUpper : ∀ r, 0 < (Z r).im)
    (hWPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) - (q.val : ℂ))
    (hZPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z r) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) + (r.val : ℂ))
    (z₀ : ℂ) (e f : Bool)
    (hCutB : ∀ q : Ioi (0 : ℝ), 100 * (P ^ 2)⁻¹ < q.val →
      ∀ r : Ioi (0 : ℝ), r.val < (P ^ 2)⁻¹ →
        ‖rationalArmLogCut (dysonConjugateIf e (W q)) (dysonConjugateIf f (Z r)) z₀‖ ≤
          300 * dysonNearFarLogConstant P * (1 + q.val)) :
    let F := dysonUndampedSignedGraphResiduePhaseKernel x t (dysonGraphEdge t x u₁ v₁)
      W Z (stieltjesSpectralPoint u₁ v₁) z₀ e f
    IntegrableOn F (Ioi (100 * (P ^ 2)⁻¹) ×ˢ Ioo 0 (P ^ 2)⁻¹) (volume.prod volume) ∧
      (∫ p in Ioi (100 * (P ^ 2)⁻¹) ×ˢ Ioo 0 (P ^ 2)⁻¹, ‖F p‖ ∂volume.prod volume) ≤
        (10 ^ 30 : ℝ) * (Real.log P) ^ 8 := by
  intro F
  let a := dysonGraphEdge t x u₁ v₁
  let s₁ := stieltjesSpectralPoint u₁ v₁
  let r := dysonResidueRadialCutoff x u₁ v₁ P
  let κ := ‖dysonSaddleHessian x u₁ v₁‖
  let ε := (P ^ 2)⁻¹
  let T := Ioi (100 * ε)
  let C := dysonNearFarLogConstant P
  let A₀ := 19200 * C ^ 3 / r
  let K := fun p : ℝ × ℝ => A₀ * halfExponentialQuarticPoleWeight p.2
  have hP0 : 0 < P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨G, -, d, -, hG, -, hSrc, -, hTarget, -, hd, -, -, hDirD, -, hr, hκ, hScale, h10r, -, -⟩ :=
    exists_dyson_source_exponential_annulus_frame x ht hv₁ hv₁ hMass₁ hMass₁ k₁ k₁ hBand₁ hBand₁
      hP hInv (by simp; positivity) (by simp)
  change 0 < r at hr; change 0 < κ at hκ; change κ * r ^ 2 / 2 = ε at hScale
  let dAsc := I * d
  have hdAscL : (6 / 7 : ℝ) ≤ ‖dAsc‖ := by rw [norm_mul, Complex.norm_I, one_mul, hd]; norm_num
  have hdAscU : ‖dAsc‖ ≤ (8 / 7 : ℝ) := by rw [norm_mul, Complex.norm_I, one_mul, hd]; norm_num
  have hDirAsc : dysonSaddleHessian x u₁ v₁ * dAsc ^ 2 = (((1 : ℝ) * κ : ℝ) : ℂ) := by
    dsimp only [dAsc]; rw [mul_pow, Complex.I_sq]; rw [show dysonSaddleHessian x u₁ v₁ * (-1 * d ^ 2) =
      -(dysonSaddleHessian x u₁ v₁ * d ^ 2) by ring, hDirD]; simp [κ]
  have hBandStrict := hBand₁.trans_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  have hWEndpoint := dyson_band_affine_phase_lift_saddle_endpoint x ht hv₁ hMass₁ k₁ hBandStrict (-1) W hWUpper
    (fun q => by rw [hWPhase]; push_cast; ring)
  have hZPhase' (q : Ioi (0 : ℝ)) : finiteDysonPhase t a x (Z q) =
      finiteDysonPhase t a x s₁ + (q.val : ℂ) * ((1 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_one, mul_one] using hZPhase q
  obtain ⟨εs, hεSign, hRay⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₁ hMass₁ k₁
    hBandStrict (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) hG hSrc hTarget hκ hDirAsc hdAscU
    hr.le ((by linarith only [hr] : r ≤ 10 * r).trans h10r) hε hScale.ge Z hZUpper hZPhase'
  obtain ⟨sAsc, hAgree⟩ := exists_signed_interval_quadratic_ray hκ hr Z s₁ G dAsc hεSign (hScale ▸ hRay)
  have hC : 11 ≤ C := (dysonNearFarLogConstant_bounds hP2).1
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hA₀ : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  obtain ⟨hKI, hKB⟩ := halfQuartic_morse_strip_integrable_integral_norm_le hP2 hr hA₀
  have hSub : Icc (-r) r ×ˢ T ⊆ Icc (-(10 * r)) (10 * r) ×ˢ T := by
    rintro ⟨p1, p2⟩ ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by linarith only [h1, hr], by linarith only [h2, hr]⟩, h3⟩
  have hKInt : IntegrableOn K (Icc (-r) r ×ˢ T) (volume.prod volume) := hKI.mono_set hSub
  have hKBound : (∫ p in Icc (-r) r ×ˢ T, ‖K p‖ ∂volume.prod volume) ≤ (10 ^ 30 : ℝ) * (Real.log P) ^ 8 := by
    have hLogP0 : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP])
    have hMono := setIntegral_mono_set hKI.norm (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ hmem => hSub hmem)
    have hCup : C ≤ 10000 * Real.log P := (dysonNearFarLogConstant_bounds hP2).2
    have hCube := pow_le_pow_left₀ hC0 hCup 3
    have hScaleM := mul_le_mul_of_nonneg_left hCube (by positivity : 0 ≤ 120000 * 19200 * Real.log P)
    have hCancel : 120000 * A₀ * r * Real.log P = 120000 * 19200 * C ^ 3 * Real.log P := by
      dsimp only [A₀]; field_simp [hr.ne']
    have h := (hMono.trans hKB).trans_eq hCancel
    have hL : (1 / 2 : ℝ) ≤ Real.log P := dyson_log_two_le_log_count hP2
    have hPow := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hL 4)
      (pow_nonneg hLogP0 4)
    have hL8 : 0 ≤ (Real.log P) ^ 8 := pow_nonneg hLogP0 8
    dsimp only [K, T] at h ⊢
    nlinarith only [h, hScaleM, hPow, hL8]
  let Fsw := fun p : ℝ × ℝ => F (p.2, p.1)
  have hFswMeas : Measurable Fsw :=
    (measurable_dysonUndampedSignedGraphResiduePhaseKernel x t a W Z s₁ z₀ e f).comp measurable_swap
  have hJacMeas : AEStronglyMeasurable (fun p : ℝ × ℝ => |κ * p.1| •
      Fsw (dysonRadialPhaseParameter κ p.1, p.2))
      ((volume.prod volume).restrict (morseSignedOpenInterval r sAsc ×ˢ T)) := by
    apply Measurable.aestronglyMeasurable
    have hMap : Measurable (fun p : ℝ × ℝ => (dysonRadialPhaseParameter κ p.1, p.2)) := by
      unfold dysonRadialPhaseParameter; fun_prop
    exact (by fun_prop : Measurable (fun p : ℝ × ℝ => |κ * p.1|)).smul (hFswMeas.comp hMap)
  have hDom (p : ℝ × ℝ) (hp : p ∈ morseSignedOpenInterval r sAsc ×ˢ T) :
      ‖|κ * p.1| • Fsw (dysonRadialPhaseParameter κ p.1, p.2)‖ ≤ ‖K p‖ := by
    have hpBox := morseSignedOpenInterval_subset_Icc hr.le sAsc hp.1
    have hpNe : p.1 ≠ 0 := by
      have h1 := hp.1; cases sAsc
      · exact (show p.1 < 0 from h1.2).ne
      · exact (show 0 < p.1 from h1.1).ne'
    have hqLocal : 0 < κ * p.1 ^ 2 / 2 := by positivity
    have hqLt : κ * p.1 ^ 2 / 2 < ε := by
      have hpLt : |p.1| < r := by
        have h1 := hp.1; cases sAsc
        · exact abs_lt.mpr ⟨h1.1, by linarith only [h1.2, hr]⟩
        · exact abs_lt.mpr ⟨by linarith only [h1.1, hr], h1.2⟩
      have hSq := (sq_lt_sq₀ (abs_nonneg p.1) hr.le).mpr hpLt
      rw [sq_abs] at hSq; rw [← hScale]; nlinarith only [hSq, hκ]
    have hrFar : 0 < p.2 := (by positivity : 0 < 100 * ε).trans hp.2
    have hZPt : positiveCurveExtension Z s₁ (κ * p.1 ^ 2 / 2) = dysonMorseRay G dAsc p.1 := hAgree p.1 hp.1
    let v := dysonMorseRay G dAsc p.1
    let w := positiveCurveExtension W s₁ p.2
    have hZAct : finiteDysonPhase t a x v = finiteDysonPhase t a x s₁ + ((κ * p.1 ^ 2 / 2 : ℝ) : ℂ) := by
      dsimp only [v]; rw [← hZPt, positiveCurveExtension_of_pos Z s₁ hqLocal]; exact hZPhase ⟨κ * p.1 ^ 2 / 2, hqLocal⟩
    have hWAct : finiteDysonPhase t a x w = finiteDysonPhase t a x s₁ - (p.2 : ℂ) := by
      dsimp only [w]; rw [positiveCurveExtension_of_pos W s₁ hrFar]; exact hWPhase ⟨p.2, hrFar⟩
    have hvU : 0 < v.im := by dsimp only [v]; rw [← hZPt, positiveCurveExtension_of_pos Z s₁ hqLocal]; exact hZUpper _
    have hwU : 0 < w.im := by dsimp only [w]; rw [positiveCurveExtension_of_pos W s₁ hrFar]; exact hWUpper _
    have hD : 0 < ‖v - w‖ := by
      apply norm_pos_iff.mpr (sub_ne_zero.mpr fun he => ?_)
      have h := congrArg (fun z => (finiteDysonPhase t a x z).re) he
      rw [hZAct, hWAct] at h; simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at h
      linarith only [h, hqLocal, hrFar]
    have hCut300 : ‖rationalArmLogCut (dysonConjugateIf e w) (dysonConjugateIf f v) z₀‖ ≤ 300 * C * (1 + p.2) := by
      have h := hCutB ⟨p.2, hrFar⟩ hp.2 ⟨κ * p.1 ^ 2 / 2, hqLocal⟩ hqLt
      rwa [← positiveCurveExtension_of_pos W s₁ hrFar, ← positiveCurveExtension_of_pos Z s₁ hqLocal, hZPt] at h
    have hPair := dysonMorse_near_far_scaled_real_pair_le x ht hv₁ hv₁ hMass₁ hMass₁ k₁ k₁ hBand₁ hBand₁
      (by linarith only [hP] : 100000 ≤ P) hN hT hInv hA hAP hX ha ha (by simp; positivity) G hG hSrc hTarget
      dAsc hdAscL hdAscU hr hκ (Or.inl rfl) hDirAsc hScale h10r W hWUpper
      (fun q => by rw [hWPhase]; push_cast; ring) hWEndpoint
      ((abs_le.mpr hpBox).trans (by linarith only [hr])) hp.2.le
    have hVelocity := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₁ hMass₁ G hG hSrc hTarget
      hdAscU h10r ((abs_le.mpr hpBox).trans (by linarith only [hr])) hκ (Or.inl rfl) hDirAsc hpNe
    have hPhaseRe : (finiteDysonPhase t a x w - finiteDysonPhase t a x v).re = -(κ * p.1 ^ 2 / 2) - p.2 := by
      rw [hWAct, hZAct]; simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]; ring
    have hBase := norm_dysonUndampedSignedGraphResiduePointKernel_le (t := t) (a := a)
      (q := κ * p.1 ^ 2 / 2) (r := p.2) x hwU hvU (by simpa only [norm_sub_rev] using hD) hPhaseRe
      (le_rfl : ‖rationalArmLogCut (dysonConjugateIf e w) (dysonConjugateIf f v) z₀‖ ≤ _)
    have hDomSc := undamped_morse_far_half_quartic_domination hC0 hqLocal.le hrFar hr
      (by positivity : 0 ≤ ‖deriv (dysonMorseRay G dAsc) p.1‖ * ‖(deriv (finiteDysonPhase t a x) w)⁻¹‖ / ‖v - w‖ ^ 2)
      (norm_nonneg _) (by convert hPair using 1; dsimp only [v, w, a, C]; ring) hCut300
    have hFPt : Fsw (dysonRadialPhaseParameter κ p.1, p.2) =
        dysonUndampedSignedGraphResiduePointKernel x t a e f z₀ w v := by
      dsimp only [Fsw, F, dysonUndampedSignedGraphResiduePhaseKernel, dysonRadialPhaseParameter]
      rw [hZPt]
    have hBase' : ‖dysonUndampedSignedGraphResiduePointKernel x t a e f z₀ w v‖ ≤
        Real.exp (-(κ * p.1 ^ 2 / 2) - p.2) *
          (‖(deriv (finiteDysonPhase t a x) v)⁻¹‖ * ‖(deriv (finiteDysonPhase t a x) w)⁻¹‖ / ‖v - w‖ ^ 2) *
          ‖rationalArmLogCut (dysonConjugateIf e w) (dysonConjugateIf f v) z₀‖ := by
      convert hBase using 1; rw [norm_sub_rev w v]; ring
    calc
      ‖|κ * p.1| • Fsw (dysonRadialPhaseParameter κ p.1, p.2)‖ =
          |κ * p.1| * ‖dysonUndampedSignedGraphResiduePointKernel x t a e f z₀ w v‖ := by
        rw [hFPt, norm_smul, Real.norm_eq_abs, abs_abs]
      _ ≤ |κ * p.1| * (Real.exp (-(κ * p.1 ^ 2 / 2) - p.2) *
          (‖(deriv (finiteDysonPhase t a x) v)⁻¹‖ * ‖(deriv (finiteDysonPhase t a x) w)⁻¹‖ / ‖v - w‖ ^ 2) *
          ‖rationalArmLogCut (dysonConjugateIf e w) (dysonConjugateIf f v) z₀‖) :=
        mul_le_mul_of_nonneg_left hBase' (abs_nonneg _)
      _ = Real.exp (-(κ * p.1 ^ 2 / 2) - p.2) *
          (‖deriv (dysonMorseRay G dAsc) p.1‖ * ‖(deriv (finiteDysonPhase t a x) w)⁻¹‖ / ‖v - w‖ ^ 2) *
          ‖rationalArmLogCut (dysonConjugateIf e w) (dysonConjugateIf f v) z₀‖ := by
        rw [hVelocity, abs_mul, abs_of_pos hκ]; dsimp only [a, v]; ring
      _ ≤ ‖K p‖ := hDomSc.trans_eq (by
        dsimp only [K, A₀]; rw [Real.norm_of_nonneg (mul_nonneg hA₀ (halfExponentialQuarticPoleWeight_nonneg hrFar.le))])
  have hJacNormMeas : AEStronglyMeasurable (fun p : ℝ × ℝ => |κ * p.1| •
      ‖Fsw (dysonRadialPhaseParameter κ p.1, p.2)‖)
      ((volume.prod volume).restrict (morseSignedOpenInterval r sAsc ×ˢ T)) := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_abs, smul_eq_mul] using hJacMeas.norm
  obtain ⟨hIsw, hBsw⟩ := quadraticPhase_pair_image_integrable_norm_le hκ hr sAsc measurableSet_Ioi
    (fun p => ‖Fsw p‖) K hKInt hKBound hJacNormMeas (fun p hp => by
      simpa only [norm_smul, Real.norm_eq_abs, abs_abs, norm_norm, abs_of_nonneg (norm_nonneg _)] using hDom p hp)
  rw [hScale] at hIsw hBsw
  have hSwInt : Integrable Fsw (((volume : Measure ℝ).restrict (Ioo 0 ε)).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict]; exact hIsw.mono' hFswMeas.aestronglyMeasurable (ae_of_all _ fun _ => le_rfl)
  have hFInt : IntegrableOn F (T ×ˢ Ioo 0 ε) (volume.prod volume) := by
    unfold IntegrableOn; rw [← Measure.prod_restrict]; exact hSwInt.swap
  have hFBnd : (∫ p in T ×ˢ Ioo 0 ε, ‖F p‖ ∂volume.prod volume) ≤ (10 ^ 30 : ℝ) * (Real.log P) ^ 8 := by
    rw [← Measure.prod_restrict, ← integral_prod_swap]
    rw [Measure.prod_restrict]
    simpa only [Fsw, Prod.swap, norm_norm] using hBsw
  exact ⟨hFInt, hFBnd⟩

private theorem dyson_damped_core_far_strip_cutoff {m : ℕ}
    (x : Fin (m + 1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im -
      Real.pi * ((k₂ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| = (10000 * P ^ 10)⁻¹)
    (hOrder : dysonGraphEdge t x u₂ v₂ < dysonGraphEdge t x u₁ v₁)
    (W Z : C(Ioi (0 : ℝ), ℂ)) (hWUpper : ∀ q, 0 < (W q).im) (hZUpper : ∀ r, 0 < (Z r).im)
    (hWPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) - (q.val : ℂ))
    (hZPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) + (r.val : ℂ))
    {w₀ : ℂ} (hw₀ : 0 < w₀.im) (hw₀Im : Real.sqrt t / 8 ≤ w₀.im) (hw₀Re : w₀.re ≤ u₁)
    (hw₀Phase : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x w₀ =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        (((100 * (P ^ 2)⁻¹ : ℝ) : ℂ)))
    (e f : Bool) :
    let F := dysonDampedSignedGraphResiduePhaseKernel x t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) W Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) w₀ e f
    IntegrableOn F (Ioi (100 * (P ^ 2)⁻¹) ×ˢ Ioo 0 (P ^ 2)⁻¹) (volume.prod volume) ∧
      (∫ p in Ioi (100 * (P ^ 2)⁻¹) ×ˢ Ioo 0 (P ^ 2)⁻¹, ‖F p‖ ∂volume.prod volume) ≤
        (10 ^ 28 : ℝ) * (Real.log P) ^ 4 := by
  intro F
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let s₁ := stieltjesSpectralPoint u₁ v₁
  let s₂ := stieltjesSpectralPoint u₂ v₂
  let rb := dysonResidueRadialCutoff x u₂ v₂ P
  let κ₂ := ‖dysonSaddleHessian x u₂ v₂‖
  let ε := (P ^ 2)⁻¹
  let T := Ioi (100 * ε)
  let C := dysonNearFarLogConstant P
  let A₀ := 232704 * Real.exp 2 * (2 * C) ^ 3 / rb
  let K := fun p : ℝ × ℝ => A₀ * halfExponentialQuarticPoleWeight p.2
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hP1)
  obtain ⟨G₂, -, d₂, -, hG₂, -, hSrc₂, -, hTarget₂, -, hd₂, -, -, hDirD₂, -, hrb, hκ₂, hScale₂, h10rb, -, -⟩ :=
    exists_dyson_source_exponential_annulus_frame x ht hv₂ hv₂ hMass₂ hMass₂ k₂ k₂ hBand₂ hBand₂
      hP hInv (by simp; positivity) (by simp)
  change 0 < rb at hrb; change 0 < κ₂ at hκ₂; change κ₂ * rb ^ 2 / 2 = ε at hScale₂
  let dAsc := I * d₂
  have hdAscL : (6 / 7 : ℝ) ≤ ‖dAsc‖ := by rw [norm_mul, Complex.norm_I, one_mul, hd₂]; norm_num
  have hdAscU : ‖dAsc‖ ≤ (8 / 7 : ℝ) := by rw [norm_mul, Complex.norm_I, one_mul, hd₂]; norm_num
  have hDirAsc : dysonSaddleHessian x u₂ v₂ * dAsc ^ 2 = (((1 : ℝ) * κ₂ : ℝ) : ℂ) := by
    dsimp only [dAsc]; rw [mul_pow, Complex.I_sq]; rw [show dysonSaddleHessian x u₂ v₂ * (-1 * d₂ ^ 2) =
      -(dysonSaddleHessian x u₂ v₂ * d₂ ^ 2) by ring, hDirD₂]; simp [κ₂]
  have hBand₁Strict := hBand₁.trans_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  have hBand₂Strict := hBand₂.trans_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  have hWEndpoint := dyson_band_affine_phase_lift_saddle_endpoint x ht hv₁ hMass₁ k₁ hBand₁Strict (-1) W hWUpper
    (fun q => by rw [hWPhase]; push_cast; ring)
  have hZPhase' (q : Ioi (0 : ℝ)) : finiteDysonPhase t b x (Z q) =
      finiteDysonPhase t b x s₂ + (q.val : ℂ) * ((1 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_one, mul_one] using hZPhase q
  obtain ⟨εs, hεSign, hRay⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₂ hMass₂ k₂
    hBand₂Strict (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) hG₂ hSrc₂ hTarget₂ hκ₂ hDirAsc hdAscU
    hrb.le ((by linarith only [hrb] : rb ≤ 10 * rb).trans h10rb) hε hScale₂.ge Z hZUpper hZPhase'
  obtain ⟨sAsc, hAgree⟩ := exists_signed_interval_quadratic_ray hκ₂ hrb Z s₂ G₂ dAsc hεSign (hScale₂ ▸ hRay)
  have hC : 11 ≤ C := (dysonNearFarLogConstant_bounds hP2).1
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hA₀ : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  obtain ⟨hKI, hKB⟩ := halfQuartic_morse_strip_integrable_integral_norm_le hP2 hrb hA₀
  have hSub : Icc (-rb) rb ×ˢ T ⊆ Icc (-(10 * rb)) (10 * rb) ×ˢ T := by
    rintro ⟨p1, p2⟩ ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by linarith only [h1, hrb], by linarith only [h2, hrb]⟩, h3⟩
  have hKInt : IntegrableOn K (Icc (-rb) rb ×ˢ T) (volume.prod volume) := hKI.mono_set hSub
  have hKBound : (∫ p in Icc (-rb) rb ×ˢ T, ‖K p‖ ∂volume.prod volume) ≤ (10 ^ 28 : ℝ) * (Real.log P) ^ 4 := by
    have hLogP0 : 0 ≤ Real.log P := Real.log_nonneg hP1
    have hMono := setIntegral_mono_set hKI.norm (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ hmem => hSub hmem)
    have hCup : C ≤ 10000 * Real.log P := (dysonNearFarLogConstant_bounds hP2).2
    have hCube := pow_le_pow_left₀ hC0 hCup 3
    have hExp2 : Real.exp 2 ≤ 9 := by
      have h1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith only [h1, Real.exp_nonneg 1]
    have hCancel : 120000 * A₀ * rb * Real.log P = 8 * 120000 * 232704 * Real.exp 2 * C ^ 3 * Real.log P := by
      dsimp only [A₀]; field_simp [hrb.ne']; ring
    have h := (hMono.trans hKB).trans_eq hCancel
    have hS1 := mul_le_mul_of_nonneg_left hCube (by positivity : 0 ≤ 8 * 120000 * 232704 * Real.exp 2 * Real.log P)
    have hS2 := mul_le_mul_of_nonneg_right hExp2 (by positivity : 0 ≤ 8 * 120000 * 232704 * (10000 * Real.log P) ^ 3 * Real.log P)
    dsimp only [K, T] at h ⊢
    nlinarith only [h, hS1, hS2, pow_nonneg hLogP0 4]
  let Fsw := fun p : ℝ × ℝ => F (p.2, p.1)
  have hFswMeas : Measurable Fsw :=
    (measurable_dysonDampedSignedGraphResiduePhaseKernel x t a b W Z s₁ s₂ w₀ e f).comp measurable_swap
  have hJacMeas : AEStronglyMeasurable (fun p : ℝ × ℝ => |κ₂ * p.1| •
      Fsw (dysonRadialPhaseParameter κ₂ p.1, p.2))
      ((volume.prod volume).restrict (morseSignedOpenInterval rb sAsc ×ˢ T)) := by
    apply Measurable.aestronglyMeasurable
    have hMap : Measurable (fun p : ℝ × ℝ => (dysonRadialPhaseParameter κ₂ p.1, p.2)) := by
      unfold dysonRadialPhaseParameter; fun_prop
    exact (by fun_prop : Measurable (fun p : ℝ × ℝ => |κ₂ * p.1|)).smul (hFswMeas.comp hMap)
  have hDom (p : ℝ × ℝ) (hp : p ∈ morseSignedOpenInterval rb sAsc ×ˢ T) :
      ‖|κ₂ * p.1| • Fsw (dysonRadialPhaseParameter κ₂ p.1, p.2)‖ ≤ ‖K p‖ := by
    have hpBox := morseSignedOpenInterval_subset_Icc hrb.le sAsc hp.1
    have hpNe : p.1 ≠ 0 := by
      have h1 := hp.1; cases sAsc
      · exact (show p.1 < 0 from h1.2).ne
      · exact (show 0 < p.1 from h1.1).ne'
    have hqv : 0 < κ₂ * p.1 ^ 2 / 2 := by positivity
    have hqvLe : κ₂ * p.1 ^ 2 / 2 ≤ ε := by
      have hSq : p.1 ^ 2 ≤ rb ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg p.1) (abs_le.mpr hpBox) 2
      rw [← hScale₂]; nlinarith only [hSq, hκ₂]
    have hqFar : 0 < p.2 := (by positivity : 0 < 100 * ε).trans hp.2
    have hZPt : positiveCurveExtension Z s₂ (κ₂ * p.1 ^ 2 / 2) = dysonMorseRay G₂ dAsc p.1 := hAgree p.1 hp.1
    let v := dysonMorseRay G₂ dAsc p.1
    let w := positiveCurveExtension W s₁ p.2
    let δ := (a - b) / t
    let C₀ := (finiteDysonPhase t a x s₁).re - (finiteDysonPhase t b x s₂).re - δ * (a + b) / 2
    have hVAct : finiteDysonPhase t b x v = finiteDysonPhase t b x s₂ + ((κ₂ * p.1 ^ 2 / 2 : ℝ) : ℂ) := by
      dsimp only [v]; rw [← hZPt, positiveCurveExtension_of_pos Z s₂ hqv]; exact hZPhase ⟨κ₂ * p.1 ^ 2 / 2, hqv⟩
    have hWAct : finiteDysonPhase t a x w = finiteDysonPhase t a x s₁ - (p.2 : ℂ) := by
      dsimp only [w]; rw [positiveCurveExtension_of_pos W s₁ hqFar]; exact hWPhase ⟨p.2, hqFar⟩
    have hvU : 0 < v.im := by dsimp only [v]; rw [← hZPt, positiveCurveExtension_of_pos Z s₂ hqv]; exact hZUpper _
    have hwU : 0 < w.im := by dsimp only [w]; rw [positiveCurveExtension_of_pos W s₁ hqFar]; exact hWUpper _
    have hHW := dyson_band_global_steep_branch_height_lower_bound_of_phase x ht hv₁ hMass₁ k₁ hBand₁Strict
      (Or.inr rfl) W hWUpper (fun q => by rw [hWPhase]; push_cast; ring) ⟨p.2, hqFar⟩
    have hHV := dyson_band_global_steep_branch_height_lower_bound_of_phase x ht hv₂ hMass₂ k₂ hBand₂Strict
      (Or.inl rfl) Z hZUpper hZPhase' ⟨κ₂ * p.1 ^ 2 / 2, hqv⟩
    have hHalfW : Real.sqrt t / 8 * Real.exp (-4 * p.2) ≤ w.im := by
      dsimp only [w]; rw [positiveCurveExtension_of_pos W s₁ hqFar]
      have h := mul_nonneg (Real.sqrt_nonneg t) (Real.exp_nonneg (-4 * p.2)); nlinarith only [hHW, h]
    have hHalfV : Real.sqrt t / 8 * Real.exp (-4 * (κ₂ * p.1 ^ 2 / 2)) ≤ v.im := by
      dsimp only [v]; rw [← hZPt, positiveCurveExtension_of_pos Z s₂ hqv]
      have h := mul_nonneg (Real.sqrt_nonneg t) (Real.exp_nonneg (-4 * (κ₂ * p.1 ^ 2 / 2))); nlinarith only [hHV, h]
    have hData := dyson_hundred_endpoint_damped_cut_data x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl k₁ k₂
      hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hOrder hw₀ hw₀Im hw₀Re hw₀Phase
      hqFar hHalfW hWAct hqv hqvLe hvU hVAct
    have hPair := dysonMorse_near_far_scaled_real_pair_le x ht hv₂ hv₁ hMass₂ hMass₁ k₂ k₁ hBand₂ hBand₁
      (by linarith only [hP] : 100000 ≤ P) hN hT hInv hA hAP hX hb ha
      (by simpa only [abs_sub_comm] using hShift.le) G₂ hG₂ hSrc₂ hTarget₂ dAsc hdAscL hdAscU
      hrb hκ₂ (Or.inl rfl) hDirAsc hScale₂ h10rb W hWUpper
      (fun q => by rw [hWPhase]; push_cast; ring) hWEndpoint
      ((abs_le.mpr hpBox).trans (by linarith only [hrb])) hp.2.le
    have hPair' : rb * dysonBandPhaseInverseRadius p.2 * ‖-(deriv (finiteDysonPhase t a x) w)⁻¹‖ *
        ‖deriv (dysonMorseRay G₂ dAsc) p.1‖ / ‖w - v‖ ^ 2 ≤ (4 * (2 * C) * (1 + p.2)) ^ 2 := by
      rw [norm_neg, norm_sub_rev w v]
      have h1 : rb * dysonBandPhaseInverseRadius p.2 * ‖(deriv (finiteDysonPhase t a x) w)⁻¹‖ *
          ‖deriv (dysonMorseRay G₂ dAsc) p.1‖ / ‖v - w‖ ^ 2 ≤ (4 * C * (1 + p.2)) ^ 2 := by
        simpa only [mul_comm, mul_left_comm, mul_assoc] using hPair
      exact h1.trans (pow_le_pow_left₀ (by positivity) (by nlinarith only [hC0, hqFar]) 2)
    have hWc : finiteDysonPhase t a x w = dysonCriticalPhase x ht a - (((1 : ℝ) * p.2 : ℝ) : ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]; simpa only [one_mul] using hWAct
    have hVc : finiteDysonPhase t b x v = dysonCriticalPhase x ht b + (((1 : ℝ) * (κ₂ * p.1 ^ 2 / 2) : ℝ) : ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]; simpa only [one_mul] using hVAct
    have hDist := dyson_mixed_steep_commonCap_half_height_geometry x ht hv₂ hv₁ hMass₂ hMass₁ rfl rfl
      hP1 hN hT hInv hA hAP hX hb ha (by simpa only [abs_sub_comm] using hShift.le)
      hqv.le hqFar.le (by have hqp : 100 * ε < p.2 := hp.2; linarith only [hqp, hqv, hε])
      (by norm_num : |(1 : ℝ)| = 1) hVc hWc hHalfV hHalfW
    have hPhaseRaw : (finiteDysonPhase t a x w - finiteDysonPhase t b x v - ((δ * (a + b) / 2 : ℝ) : ℂ)).re =
        C₀ - κ₂ * p.1 ^ 2 / 2 - p.2 := by
      dsimp only [C₀]; rw [hWAct, hVAct]; simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]; ring
    have hBound := norm_damped_signed_morse_kernel_le_half_quartic x (by linarith only [hC] : 11 ≤ 2 * C)
      hqv.le (by linarith only [hqvLe, hε1] : κ₂ * p.1 ^ 2 / 2 ≤ 100) hqFar hrb
      (g₁ := -(deriv (finiteDysonPhase t a x) w)⁻¹) (g₂ := deriv (dysonMorseRay G₂ dAsc) p.1)
      hwU hvU (by rw [norm_sub_rev]; exact hDist.1)
      (by simpa only [C₀, δ, a, b, w, v, add_comm] using hData)
      hPhaseRaw hPair' e f
    have hVelocity := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
      hdAscU ((by linarith only [hrb] : rb ≤ 10 * rb).trans h10rb) (abs_le.mpr hpBox)
      hκ₂ (Or.inl rfl) hDirAsc hpNe
    have hNorm : ‖|κ₂ * p.1| • Fsw (dysonRadialPhaseParameter κ₂ p.1, p.2)‖ =
        ‖dysonConjugateIf e (-(deriv (finiteDysonPhase t a x) w)⁻¹) *
          dysonConjugateIf f (deriv (dysonMorseRay G₂ dAsc) p.1) *
          Complex.exp (finiteDysonPhase t a x (dysonConjugateIf e w) -
            finiteDysonPhase t b x (dysonConjugateIf f v) - ((δ * (a + b) / 2 : ℝ) : ℂ)) *
          exponentialArmLogCut δ (dysonConjugateIf e w) (dysonConjugateIf f v) w₀ /
          (dysonConjugateIf e w - dysonConjugateIf f v) ^ 2‖ := by
      dsimp only [Fsw, F, dysonDampedSignedGraphResiduePhaseKernel, dysonDampedSignedGraphResiduePointKernel,
        dysonRadialPhaseParameter]
      rw [hZPt]
      simp only [norm_smul, Real.norm_eq_abs, abs_abs, norm_div, norm_pow, norm_mul,
        norm_dysonConjugateIf, norm_neg, hVelocity, abs_mul, abs_of_pos hκ₂]
      ring
    rw [hNorm]
    exact hBound.trans_eq (by
      dsimp only [K, A₀]; rw [Real.norm_of_nonneg (mul_nonneg hA₀ (halfExponentialQuarticPoleWeight_nonneg hqFar.le))])
  have hJacNormMeas : AEStronglyMeasurable (fun p : ℝ × ℝ => |κ₂ * p.1| •
      ‖Fsw (dysonRadialPhaseParameter κ₂ p.1, p.2)‖)
      ((volume.prod volume).restrict (morseSignedOpenInterval rb sAsc ×ˢ T)) := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_abs, smul_eq_mul] using hJacMeas.norm
  obtain ⟨hIsw, hBsw⟩ := quadraticPhase_pair_image_integrable_norm_le hκ₂ hrb sAsc measurableSet_Ioi
    (fun p => ‖Fsw p‖) K hKInt hKBound hJacNormMeas (fun p hp => by
      simpa only [norm_smul, Real.norm_eq_abs, abs_abs, norm_norm, abs_of_nonneg (norm_nonneg _)] using hDom p hp)
  rw [hScale₂] at hIsw hBsw
  have hSwInt : Integrable Fsw (((volume : Measure ℝ).restrict (Ioo 0 ε)).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict]; exact hIsw.mono' hFswMeas.aestronglyMeasurable (ae_of_all _ fun _ => le_rfl)
  have hFInt : IntegrableOn F (T ×ˢ Ioo 0 ε) (volume.prod volume) := by
    unfold IntegrableOn; rw [← Measure.prod_restrict]; exact hSwInt.swap
  have hFBnd : (∫ p in T ×ˢ Ioo 0 ε, ‖F p‖ ∂volume.prod volume) ≤ (10 ^ 28 : ℝ) * (Real.log P) ^ 4 := by
    rw [← Measure.prod_restrict, ← integral_prod_swap, Measure.prod_restrict]
    simpa only [Fsw, Prod.swap, norm_norm] using hBsw
  exact ⟨hFInt, hFBnd⟩

private theorem dyson_damped_core_far_strip_remote {m : ℕ}
    (x : Fin (m + 1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im -
      Real.pi * ((k₂ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| = (10000 * P ^ 10)⁻¹)
    (hOrder : dysonGraphEdge t x u₂ v₂ < dysonGraphEdge t x u₁ v₁)
    (W Z : C(Ioi (0 : ℝ), ℂ)) (hWUpper : ∀ q, 0 < (W q).im) (hZUpper : ∀ r, 0 < (Z r).im)
    (hWPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) - (q.val : ℂ))
    (hZPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) + (r.val : ℂ))
    (hWRe : ∀ q, |(W q).re| ≤ 200 * P ^ 5)
    {w_rem : ℂ}
    (hRemRe : w_rem.re ≤ -(200 * P ^ 5 + ((dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂) / t)⁻¹ + 1))
    (hRemIm : 2 * ((dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂) / t) * |w_rem.im| ≤ 1)
    (e f : Bool) :
    let F := dysonDampedSignedGraphResiduePhaseKernel x t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) W Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) w_rem e f
    IntegrableOn F (Ioi (100 * (P ^ 2)⁻¹) ×ˢ Ioo 0 (P ^ 2)⁻¹) (volume.prod volume) ∧
      (∫ p in Ioi (100 * (P ^ 2)⁻¹) ×ˢ Ioo 0 (P ^ 2)⁻¹, ‖F p‖ ∂volume.prod volume) ≤
        (10 ^ 30 : ℝ) * (Real.log P) ^ 8 := by
  intro F
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let δ := (a - b) / t
  let s₁ := stieltjesSpectralPoint u₁ v₁
  let s₂ := stieltjesSpectralPoint u₂ v₂
  let rb := dysonResidueRadialCutoff x u₂ v₂ P
  let κ₂ := ‖dysonSaddleHessian x u₂ v₂‖
  let ε := (P ^ 2)⁻¹
  let T := Ioi (100 * ε)
  let C := dysonNearFarLogConstant P
  let A₀ := 19200 * C ^ 3 / rb
  let K := fun p : ℝ × ℝ => A₀ * halfExponentialQuarticPoleWeight p.2
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hδ : 0 < δ := div_pos (sub_pos.mpr hOrder) ht
  have hδLe : δ ≤ (10000 * P ^ 9)⁻¹ := by
    have hEq : δ = (10000 * P ^ 10)⁻¹ / t := by dsimp only [δ]; rw [← hShift, abs_of_pos (sub_pos.mpr hOrder)]
    rw [hEq, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hInv (by positivity)).trans_eq (by field_simp [hP0.ne'])
  obtain ⟨G₂, -, d₂, -, hG₂, -, hSrc₂, -, hTarget₂, -, hd₂, -, -, hDirD₂, -, hrb, hκ₂, hScale₂, h10rb, -, -⟩ :=
    exists_dyson_source_exponential_annulus_frame x ht hv₂ hv₂ hMass₂ hMass₂ k₂ k₂ hBand₂ hBand₂
      hP hInv (by simp; positivity) (by simp)
  change 0 < rb at hrb; change 0 < κ₂ at hκ₂; change κ₂ * rb ^ 2 / 2 = ε at hScale₂
  let dAsc := I * d₂
  have hdAscL : (6 / 7 : ℝ) ≤ ‖dAsc‖ := by rw [norm_mul, Complex.norm_I, one_mul, hd₂]; norm_num
  have hdAscU : ‖dAsc‖ ≤ (8 / 7 : ℝ) := by rw [norm_mul, Complex.norm_I, one_mul, hd₂]; norm_num
  have hDirAsc : dysonSaddleHessian x u₂ v₂ * dAsc ^ 2 = (((1 : ℝ) * κ₂ : ℝ) : ℂ) := by
    dsimp only [dAsc]; rw [mul_pow, Complex.I_sq]; rw [show dysonSaddleHessian x u₂ v₂ * (-1 * d₂ ^ 2) =
      -(dysonSaddleHessian x u₂ v₂ * d₂ ^ 2) by ring, hDirD₂]; simp [κ₂]
  have hBand₁Strict := hBand₁.trans_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  have hBand₂Strict := hBand₂.trans_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  have hWEndpoint := dyson_band_affine_phase_lift_saddle_endpoint x ht hv₁ hMass₁ k₁ hBand₁Strict (-1) W hWUpper
    (fun q => by rw [hWPhase]; push_cast; ring)
  have hZPhase' (q : Ioi (0 : ℝ)) : finiteDysonPhase t b x (Z q) =
      finiteDysonPhase t b x s₂ + (q.val : ℂ) * ((1 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_one, mul_one] using hZPhase q
  obtain ⟨εs, hεSign, hRay⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₂ hMass₂ k₂
    hBand₂Strict (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) hG₂ hSrc₂ hTarget₂ hκ₂ hDirAsc hdAscU
    hrb.le ((by linarith only [hrb] : rb ≤ 10 * rb).trans h10rb) hε hScale₂.ge Z hZUpper hZPhase'
  obtain ⟨sAsc, hAgree⟩ := exists_signed_interval_quadratic_ray hκ₂ hrb Z s₂ G₂ dAsc hεSign (hScale₂ ▸ hRay)
  have hC : 11 ≤ C := (dysonNearFarLogConstant_bounds hP2).1
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hA₀ : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  obtain ⟨hKI, hKB⟩ := halfQuartic_morse_strip_integrable_integral_norm_le hP2 hrb hA₀
  have hSub : Icc (-rb) rb ×ˢ T ⊆ Icc (-(10 * rb)) (10 * rb) ×ˢ T := by
    rintro ⟨p1, p2⟩ ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by linarith only [h1, hrb], by linarith only [h2, hrb]⟩, h3⟩
  have hKInt : IntegrableOn K (Icc (-rb) rb ×ˢ T) (volume.prod volume) := hKI.mono_set hSub
  have hKBound : (∫ p in Icc (-rb) rb ×ˢ T, ‖K p‖ ∂volume.prod volume) ≤ (10 ^ 30 : ℝ) * (Real.log P) ^ 8 := by
    have hLogP0 : 0 ≤ Real.log P := Real.log_nonneg hP1
    have hMono := setIntegral_mono_set hKI.norm (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ hmem => hSub hmem)
    have hCup : C ≤ 10000 * Real.log P := (dysonNearFarLogConstant_bounds hP2).2
    have hCube := pow_le_pow_left₀ hC0 hCup 3
    have hScaleM := mul_le_mul_of_nonneg_left hCube (by positivity : 0 ≤ 120000 * 19200 * Real.log P)
    have hCancel : 120000 * A₀ * rb * Real.log P = 120000 * 19200 * C ^ 3 * Real.log P := by
      dsimp only [A₀]; field_simp [hrb.ne']
    have h := (hMono.trans hKB).trans_eq hCancel
    have hL : (1 / 2 : ℝ) ≤ Real.log P := dyson_log_two_le_log_count hP2
    have hPow := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hL 4)
      (pow_nonneg hLogP0 4)
    have hL8 : 0 ≤ (Real.log P) ^ 8 := pow_nonneg hLogP0 8
    dsimp only [K, T] at h ⊢
    nlinarith only [h, hScaleM, hPow, hL8]
  -- Helper: observation error at any `z` with `|z.re| ≤ 200 * P ^ 5` and saddle error
  let B := dysonMixedSourceRadius x ht a b A
  have hB := dysonMixedSourceRadius_bounds x ht (a := a) (b := b) hA
  have hRadius := dysonMixedSourceRadius_le_commonCap_cube x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
    hP1 hN hT hInv hA hAP hX ha hb
  have hCrit₁ := dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl
  have hCrit₂ := dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl
  have hShiftOne : |a - b| ≤ 1 := hShift.le.trans (inv_le_one_of_one_le₀ (by
    have h10 : 1 ≤ P ^ 10 := one_le_pow₀ hP1; nlinarith only [h10]))
  have hSaddleErr : ‖finiteDysonPhase t a x s₁ - finiteDysonPhase t b x s₂‖ ≤ 1 := by
    have hObs := dyson_mixed_observation_phase_error_le x ht hP1 hN hInv hShiftOne hB.2.1 hB.2.2
      (s := 0) (z := 0) (by simp; linarith only [hB.1])
    rw [hCrit₁, hCrit₂] at hObs
    have hP3 : 1 ≤ P ^ 3 := one_le_pow₀ hP1
    have h3B : 3 + 2 * B + 0 ≤ 515 * P ^ 3 := by linarith only [hRadius, hP3]
    have h1 : |a - b| * P * (3 + 2 * B + 0) ≤ (10000 * P ^ 10)⁻¹ * P * (515 * P ^ 3) := by
      rw [hShift]; exact mul_le_mul_of_nonneg_left h3B (by positivity)
    have hEq : (10000 * P ^ 10)⁻¹ * P * (515 * P ^ 3) = 515 / (10000 * P ^ 6) := by field_simp [hP0.ne']
    have hP6 : 1 ≤ P ^ 6 := one_le_pow₀ hP1
    have hLe : 515 / (10000 * P ^ 6) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hP6])
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hObs.trans (h1.trans (hEq.le.trans hLe)))
  have hPhaseShiftRe (z : ℂ) (hz : |z.re| ≤ 200 * P ^ 5) :
      |(finiteDysonPhase t b x z - finiteDysonPhase t a x z).re| ≤ 1 := by
    rw [finiteDysonPhase_observation_sub x ht b a z]
    have hRe : (((a - b : ℝ) : ℂ) / (t : ℂ) * (z - ((b + a) / 2 : ℝ))).re =
        δ * (z.re - (b + a) / 2) := by
      rw [← Complex.ofReal_div]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, δ]
    rw [hRe, abs_mul, abs_of_pos hδ]
    have hZ : |z.re - (b + a) / 2| ≤ 201 * P ^ 5 := by
      have hP5 : P ≤ P ^ 5 := le_self_pow₀ hP1 (by norm_num)
      have h1 := (abs_sub_le z.re 0 ((b + a) / 2))
      simp only [sub_zero, zero_sub, abs_neg] at h1
      have h2 : |(b + a) / 2| ≤ P := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [abs_add_le b a, ha, hb]
      linarith only [h1, hz, h2, hP5]
    have h1 := mul_le_mul hδLe hZ (abs_nonneg _) (by positivity)
    have hEq : (10000 * P ^ 9)⁻¹ * (201 * P ^ 5) = 201 / (10000 * P ^ 4) := by field_simp [hP0.ne']
    have hP4 : 1 ≤ P ^ 4 := one_le_pow₀ hP1
    exact h1.trans (hEq.le.trans ((div_le_one (by positivity)).mpr (by linarith only [hP4])))
  let Fsw := fun p : ℝ × ℝ => F (p.2, p.1)
  have hFswMeas : Measurable Fsw :=
    (measurable_dysonDampedSignedGraphResiduePhaseKernel x t a b W Z s₁ s₂ w_rem e f).comp measurable_swap
  have hJacMeas : AEStronglyMeasurable (fun p : ℝ × ℝ => |κ₂ * p.1| •
      Fsw (dysonRadialPhaseParameter κ₂ p.1, p.2))
      ((volume.prod volume).restrict (morseSignedOpenInterval rb sAsc ×ˢ T)) := by
    apply Measurable.aestronglyMeasurable
    have hMap : Measurable (fun p : ℝ × ℝ => (dysonRadialPhaseParameter κ₂ p.1, p.2)) := by
      unfold dysonRadialPhaseParameter; fun_prop
    exact (by fun_prop : Measurable (fun p : ℝ × ℝ => |κ₂ * p.1|)).smul (hFswMeas.comp hMap)
  have hDom (p : ℝ × ℝ) (hp : p ∈ morseSignedOpenInterval rb sAsc ×ˢ T) :
      ‖|κ₂ * p.1| • Fsw (dysonRadialPhaseParameter κ₂ p.1, p.2)‖ ≤ ‖K p‖ := by
    have hpBox := morseSignedOpenInterval_subset_Icc hrb.le sAsc hp.1
    have hpNe : p.1 ≠ 0 := by
      have h1 := hp.1; cases sAsc
      · exact (show p.1 < 0 from h1.2).ne
      · exact (show 0 < p.1 from h1.1).ne'
    have hqv : 0 < κ₂ * p.1 ^ 2 / 2 := by positivity
    have hqvLe : κ₂ * p.1 ^ 2 / 2 ≤ ε := by
      have hSq : p.1 ^ 2 ≤ rb ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg p.1) (abs_le.mpr hpBox) 2
      rw [← hScale₂]; nlinarith only [hSq, hκ₂]
    have hqFar : 0 < p.2 := (by positivity : 0 < 100 * ε).trans hp.2
    have hZPt : positiveCurveExtension Z s₂ (κ₂ * p.1 ^ 2 / 2) = dysonMorseRay G₂ dAsc p.1 := hAgree p.1 hp.1
    let v := dysonMorseRay G₂ dAsc p.1
    let w := positiveCurveExtension W s₁ p.2
    let sw := dysonConjugateIf e w
    let sv := dysonConjugateIf f v
    have hVAct : finiteDysonPhase t b x v = finiteDysonPhase t b x s₂ + ((κ₂ * p.1 ^ 2 / 2 : ℝ) : ℂ) := by
      dsimp only [v]; rw [← hZPt, positiveCurveExtension_of_pos Z s₂ hqv]; exact hZPhase ⟨κ₂ * p.1 ^ 2 / 2, hqv⟩
    have hWAct : finiteDysonPhase t a x w = finiteDysonPhase t a x s₁ - (p.2 : ℂ) := by
      dsimp only [w]; rw [positiveCurveExtension_of_pos W s₁ hqFar]; exact hWPhase ⟨p.2, hqFar⟩
    have hvU : 0 < v.im := by dsimp only [v]; rw [← hZPt, positiveCurveExtension_of_pos Z s₂ hqv]; exact hZUpper _
    have hwU : 0 < w.im := by dsimp only [w]; rw [positiveCurveExtension_of_pos W s₁ hqFar]; exact hWUpper _
    have hSwRe : |sw.re| ≤ 200 * P ^ 5 := by
      have h1 : w = W ⟨p.2, hqFar⟩ := positiveCurveExtension_of_pos W s₁ hqFar
      dsimp only [sw]; rw [h1]
      cases e <;> simpa only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true, Complex.conj_re]
        using hWRe ⟨p.2, hqFar⟩
    have hSvRe : |sv.re| ≤ 200 * P ^ 5 := by
      have hVNorm : ‖v‖ ≤ 3 * P := norm_dyson_band_phase_point_le_three_commonCap x ht hv₂ hMass₂ k₂
        hBand₂ hP hN hT hInv hb (σ := 1) (q := κ₂ * p.1 ^ 2 / 2) (Or.inl rfl) hqv.le
        (by linarith only [hqvLe, hε]) hvU (by simpa only [one_mul] using hVAct)
      have hP5 : P ≤ P ^ 5 := le_self_pow₀ hP1 (by norm_num)
      have h1 : |sv.re| ≤ ‖v‖ := by
        dsimp only [sv]
        cases f <;> simpa only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true, Complex.conj_re]
          using Complex.abs_re_le_norm v
      linarith only [h1, hVNorm, hP5, hP0]
    -- Bound `‖exp(Φ_a(sw) - Φ_b(sv) - δ(a+b)/2) * exponentialArmLogCut δ sw sv w_rem‖ ≤ 20 * exp(-qv - q)`
    have hELP (z : ℂ) (hz : |z.re| ≤ 200 * P ^ 5) :
        ‖exponentialLogPrimitive ((δ : ℂ) * (z - w_rem)) -
          exponentialLogPrimitive ((δ : ℂ) * (z - conj w_rem))‖ ≤ 1 := by
      have hRe1 : 1 ≤ ((δ : ℂ) * (z - w_rem)).re := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
        have h1 := (abs_le.mp hz).1
        have hmul := mul_le_mul_of_nonneg_left (show δ⁻¹ ≤ z.re - w_rem.re by linarith only [h1, hRemRe]) hδ.le
        rwa [mul_inv_cancel₀ hδ.ne'] at hmul
      have hRe2 : 1 ≤ ((δ : ℂ) * (z - conj w_rem)).re := by
        simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.sub_re, Complex.conj_re] using hRe1
      have h := norm_exponentialLogPrimitive_sub_le_of_re_ge_one hRe1 hRe2
      have hD : ‖(δ : ℂ) * (z - w_rem) - (δ : ℂ) * (z - conj w_rem)‖ = 2 * δ * |w_rem.im| := by
        rw [show (δ : ℂ) * (z - w_rem) - (δ : ℂ) * (z - conj w_rem) = (δ : ℂ) * (conj w_rem - w_rem) by ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, norm_conj_sub_self]; ring
      rw [hD] at h
      exact h.trans hRemIm
    have hwN : ∀ i, sw ≠ (x i : ℂ) := fun i => dysonConjugateIf_ne_real_of_upper hwU e (x i)
    have hvN : ∀ i, sv ≠ (x i : ℂ) := fun i => dysonConjugateIf_ne_real_of_upper hvU f (x i)
    have hTwo := dyson_normalized_exponential_cut_eq_two_original_colors x ht a b hwN hvN w_rem
    have hExpEq : Complex.exp (finiteDysonPhase t a x sw - finiteDysonPhase t b x sv - ((δ * (a + b) / 2 : ℝ) : ℂ)) =
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a sw /
          gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b sv *
          Complex.exp (-((δ * (a + b) / 2 : ℝ) : ℂ)) := by
      rw [show finiteDysonPhase t a x sw - finiteDysonPhase t b x sv - ((δ * (a + b) / 2 : ℝ) : ℂ) =
        (finiteDysonPhase t a x sw - finiteDysonPhase t b x sv) + (-((δ * (a + b) / 2 : ℝ) : ℂ)) by ring,
        Complex.exp_add, exp_finiteDysonPhase_difference_eq_gaussianInverseHeat_ratio x t a b hwN hvN]; rfl
    have hRatioA : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a sw /
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a sv‖ ≤
        Real.exp 2 * Real.exp (-(κ₂ * p.1 ^ 2 / 2) - p.2) := by
      rw [div_eq_mul_inv, ← exp_finiteDysonPhase_difference_eq_gaussianInverseHeat_ratio x t a a hwN hvN,
        Complex.norm_exp, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [Complex.sub_re, re_finiteDysonPhase_dysonConjugateIf_of_upper x t a hwU e,
        re_finiteDysonPhase_dysonConjugateIf_of_upper x t a hvU f]
      have hId : (finiteDysonPhase t a x w).re - (finiteDysonPhase t a x v).re =
          -(κ₂ * p.1 ^ 2 / 2) - p.2 + (finiteDysonPhase t a x s₁ - finiteDysonPhase t b x s₂).re +
            (finiteDysonPhase t b x v - finiteDysonPhase t a x v).re := by
        rw [hWAct, hVAct]; simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]; ring
      rw [hId]
      have h1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans hSaddleErr)).2
      have h2 := (abs_le.mp (hPhaseShiftRe v (by
        have h := hSvRe; dsimp only [sv] at h
        cases f <;> simpa only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true, Complex.conj_re] using h))).2
      linarith only [h1, h2]
    have hRatioB : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b sw /
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b sv‖ ≤
        Real.exp 2 * Real.exp (-(κ₂ * p.1 ^ 2 / 2) - p.2) := by
      rw [div_eq_mul_inv, ← exp_finiteDysonPhase_difference_eq_gaussianInverseHeat_ratio x t b b hwN hvN,
        Complex.norm_exp, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [Complex.sub_re, re_finiteDysonPhase_dysonConjugateIf_of_upper x t b hwU e,
        re_finiteDysonPhase_dysonConjugateIf_of_upper x t b hvU f]
      have hId : (finiteDysonPhase t b x w).re - (finiteDysonPhase t b x v).re =
          -(κ₂ * p.1 ^ 2 / 2) - p.2 + (finiteDysonPhase t a x s₁ - finiteDysonPhase t b x s₂).re +
            (finiteDysonPhase t b x w - finiteDysonPhase t a x w).re := by
        rw [hWAct, hVAct]; simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]; ring
      rw [hId]
      have h1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans hSaddleErr)).2
      have h2 := (abs_le.mp (hPhaseShiftRe w (by
        have h := hSwRe; dsimp only [sw] at h
        cases e <;> simpa only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true, Complex.conj_re] using h))).2
      linarith only [h1, h2]
    have hExpCut : ‖Complex.exp (finiteDysonPhase t a x sw - finiteDysonPhase t b x sv -
        ((δ * (a + b) / 2 : ℝ) : ℂ)) * exponentialArmLogCut δ sw sv w_rem‖ ≤
        20 * Real.exp (-(κ₂ * p.1 ^ 2 / 2) - p.2) := by
      rw [hExpEq]
      change ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a sw /
          gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b sv *
          Complex.exp (-((δ * (a + b) / 2 : ℝ) : ℂ))) * exponentialArmLogCut δ sw sv w_rem‖ ≤ _
      rw [hTwo]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have hB1 := (mul_le_mul hRatioB (hELP sw hSwRe) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      have hA1 := (mul_le_mul hRatioA (hELP sv hSvRe) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      have hE2 : Real.exp 2 ≤ 9 := by
        have h1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith only [h1, Real.exp_nonneg 1]
      have hExpNN : 0 ≤ Real.exp (-(κ₂ * p.1 ^ 2 / 2) - p.2) := Real.exp_nonneg _
      nlinarith only [hB1, hA1, hE2, hExpNN]
    have hPair := dysonMorse_near_far_scaled_real_pair_le x ht hv₂ hv₁ hMass₂ hMass₁ k₂ k₁ hBand₂ hBand₁
      (by linarith only [hP] : 100000 ≤ P) hN hT hInv hA hAP hX hb ha
      (by simpa only [abs_sub_comm] using hShift.le) G₂ hG₂ hSrc₂ hTarget₂ dAsc hdAscL hdAscU
      hrb hκ₂ (Or.inl rfl) hDirAsc hScale₂ h10rb W hWUpper
      (fun q => by rw [hWPhase]; push_cast; ring) hWEndpoint
      ((abs_le.mpr hpBox).trans (by linarith only [hrb])) hp.2.le
    have hVelocity := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
      hdAscU ((by linarith only [hrb] : rb ≤ 10 * rb).trans h10rb) (abs_le.mpr hpBox)
      hκ₂ (Or.inl rfl) hDirAsc hpNe
    have hHW := dyson_band_global_steep_branch_height_lower_bound_of_phase x ht hv₁ hMass₁ k₁ hBand₁Strict
      (Or.inr rfl) W hWUpper (fun q => by rw [hWPhase]; push_cast; ring) ⟨p.2, hqFar⟩
    have hHV := dyson_band_global_steep_branch_height_lower_bound_of_phase x ht hv₂ hMass₂ k₂ hBand₂Strict
      (Or.inl rfl) Z hZUpper hZPhase' ⟨κ₂ * p.1 ^ 2 / 2, hqv⟩
    have hHalfW : Real.sqrt t / 8 * Real.exp (-4 * p.2) ≤ w.im := by
      dsimp only [w]; rw [positiveCurveExtension_of_pos W s₁ hqFar]
      have h := mul_nonneg (Real.sqrt_nonneg t) (Real.exp_nonneg (-4 * p.2)); nlinarith only [hHW, h]
    have hHalfV : Real.sqrt t / 8 * Real.exp (-4 * (κ₂ * p.1 ^ 2 / 2)) ≤ v.im := by
      dsimp only [v]; rw [← hZPt, positiveCurveExtension_of_pos Z s₂ hqv]
      have h := mul_nonneg (Real.sqrt_nonneg t) (Real.exp_nonneg (-4 * (κ₂ * p.1 ^ 2 / 2))); nlinarith only [hHV, h]
    have hWc : finiteDysonPhase t a x w = dysonCriticalPhase x ht a - (((1 : ℝ) * p.2 : ℝ) : ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]; simpa only [one_mul] using hWAct
    have hVc : finiteDysonPhase t b x v = dysonCriticalPhase x ht b + (((1 : ℝ) * (κ₂ * p.1 ^ 2 / 2) : ℝ) : ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]; simpa only [one_mul] using hVAct
    have hDist := dyson_mixed_steep_commonCap_half_height_geometry x ht hv₂ hv₁ hMass₂ hMass₁ rfl rfl
      hP1 hN hT hInv hA hAP hX hb ha (by simpa only [abs_sub_comm] using hShift.le)
      hqv.le hqFar.le (by have hqp : 100 * ε < p.2 := hp.2; linarith only [hqp, hqv, hε])
      (by norm_num : |(1 : ℝ)| = 1) hVc hWc hHalfV hHalfW
    have hSignedD : ‖v - w‖ ≤ ‖sw - sv‖ := by
      rw [norm_sub_rev v w]; exact norm_sub_le_signed_sub_of_upper hwU hvU e f
    have hDivLe : ‖deriv (dysonMorseRay G₂ dAsc) p.1‖ * ‖(deriv (finiteDysonPhase t a x) w)⁻¹‖ / ‖sw - sv‖ ^ 2 ≤
        ‖deriv (dysonMorseRay G₂ dAsc) p.1‖ * ‖(deriv (finiteDysonPhase t a x) w)⁻¹‖ / ‖v - w‖ ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hDist.1)
        (pow_le_pow_left₀ (norm_nonneg _) hSignedD 2)
    have hDomSc := undamped_morse_far_half_quartic_domination hC0 hqv.le hqFar hrb
      (by positivity : 0 ≤ ‖deriv (dysonMorseRay G₂ dAsc) p.1‖ * ‖(deriv (finiteDysonPhase t a x) w)⁻¹‖ / ‖v - w‖ ^ 2)
      (by norm_num : (0 : ℝ) ≤ 20)
      (by convert hPair using 1; dsimp only [v, w, a, C]; ring)
      (by nlinarith only [hC, hqFar] : (20 : ℝ) ≤ 300 * C * (1 + p.2))
    have hNorm : ‖|κ₂ * p.1| • Fsw (dysonRadialPhaseParameter κ₂ p.1, p.2)‖ =
        (‖deriv (dysonMorseRay G₂ dAsc) p.1‖ * ‖(deriv (finiteDysonPhase t a x) w)⁻¹‖ / ‖sw - sv‖ ^ 2) *
          ‖Complex.exp (finiteDysonPhase t a x sw - finiteDysonPhase t b x sv - ((δ * (a + b) / 2 : ℝ) : ℂ)) *
            exponentialArmLogCut δ sw sv w_rem‖ := by
      dsimp only [Fsw, F, dysonDampedSignedGraphResiduePhaseKernel, dysonDampedSignedGraphResiduePointKernel,
        dysonRadialPhaseParameter, sw, sv, w, v]
      rw [hZPt]
      simp only [norm_smul, Real.norm_eq_abs, abs_abs, norm_div, norm_pow, norm_mul,
        norm_dysonConjugateIf, norm_neg, hVelocity, abs_mul, abs_of_pos hκ₂]
      ring
    rw [hNorm]
    have hStep := mul_le_mul hDivLe hExpCut (norm_nonneg _) (by positivity)
    exact (hStep.trans_eq (by ring)).trans (hDomSc.trans_eq (by
      dsimp only [K, A₀]; rw [Real.norm_of_nonneg (mul_nonneg hA₀ (halfExponentialQuarticPoleWeight_nonneg hqFar.le))]))
  have hJacNormMeas : AEStronglyMeasurable (fun p : ℝ × ℝ => |κ₂ * p.1| •
      ‖Fsw (dysonRadialPhaseParameter κ₂ p.1, p.2)‖)
      ((volume.prod volume).restrict (morseSignedOpenInterval rb sAsc ×ˢ T)) := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_abs, smul_eq_mul] using hJacMeas.norm
  obtain ⟨hIsw, hBsw⟩ := quadraticPhase_pair_image_integrable_norm_le hκ₂ hrb sAsc measurableSet_Ioi
    (fun p => ‖Fsw p‖) K hKInt hKBound hJacNormMeas (fun p hp => by
      simpa only [norm_smul, Real.norm_eq_abs, abs_abs, norm_norm, abs_of_nonneg (norm_nonneg _)] using hDom p hp)
  rw [hScale₂] at hIsw hBsw
  have hSwInt : Integrable Fsw (((volume : Measure ℝ).restrict (Ioo 0 ε)).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict]; exact hIsw.mono' hFswMeas.aestronglyMeasurable (ae_of_all _ fun _ => le_rfl)
  have hFInt : IntegrableOn F (T ×ˢ Ioo 0 ε) (volume.prod volume) := by
    unfold IntegrableOn; rw [← Measure.prod_restrict]; exact hSwInt.swap
  have hFBnd : (∫ p in T ×ˢ Ioo 0 ε, ‖F p‖ ∂volume.prod volume) ≤ (10 ^ 30 : ℝ) * (Real.log P) ^ 8 := by
    rw [← Measure.prod_restrict, ← integral_prod_swap, Measure.prod_restrict]
    simpa only [Fsw, Prod.swap, norm_norm] using hBsw
  exact ⟨hFInt, hFBnd⟩

/-! ## Section 3: Full `Ioi 0 ×ˢ Ioo 0 ε` strip bounds (cutoff and remote, undamped and damped) -/

private theorem dyson_undamped_core_cutoff_full_strip_bound {m : ℕ}
    (x : Fin (m + 1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im -
      Real.pi * ((k₂ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| ≤ (10000 * P ^ 10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁‖ ≤
      8 * P * |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂|)
    (W Z : C(Ioi (0 : ℝ), ℂ)) (hWUpper : ∀ q, 0 < (W q).im) (hZUpper : ∀ r, 0 < (Z r).im)
    (hWPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) - (q.val : ℂ))
    (hZPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z r) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) + (r.val : ℂ))
    {z₀ : ℂ} (hz₀ : 0 < z₀.im) (hz₀Im : Real.sqrt t / 8 ≤ z₀.im)
    (hz₀Re : z₀.re ≤ u₂ - (5 / 2 : ℝ) * dysonResidueRadialCutoff x u₂ v₂ P)
    (hz₀Phase : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₀ =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) +
        (((100 * (P ^ 2)⁻¹ : ℝ) : ℂ)))
    (e f : Bool) :
    let F := dysonUndampedSignedGraphResiduePhaseKernel x t (dysonGraphEdge t x u₁ v₁)
      W Z (stieltjesSpectralPoint u₁ v₁) z₀ e f
    IntegrableOn F (Ioi (0 : ℝ) ×ˢ Ioo 0 (P ^ 2)⁻¹) (volume.prod volume) ∧
      (∫ p in Ioi (0 : ℝ) ×ˢ Ioo 0 (P ^ 2)⁻¹, ‖F p‖ ∂volume.prod volume) ≤
        (2 * 10 ^ 30 : ℝ) * (Real.log P) ^ 8 := by
  intro F
  let a := dysonGraphEdge t x u₁ v₁
  let s₁ := stieltjesSpectralPoint u₁ v₁
  let ra := dysonResidueRadialCutoff x u₁ v₁ P
  let rb := dysonResidueRadialCutoff x u₂ v₂ P
  let κ := ‖dysonSaddleHessian x u₁ v₁‖
  let ε := (P ^ 2)⁻¹
  let C := dysonNearFarLogConstant P
  have hP0 : 0 < P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have h100ε : 100 * ε ≤ 1 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000000) hP 2
    rw [show 100 * ε = 100 / P ^ 2 by dsimp only [ε]; ring, div_le_one (by positivity)]; linarith only [h]
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP, Real.exp_one_lt_d9])
  have hLog8 : 1 ≤ (Real.log P) ^ 8 := one_le_pow₀ hLog
  have hBand₁Strict := hBand₁.trans_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  obtain ⟨-, hNear₂, hRatio₁, -, -, -⟩ := dyson_mixed_intrinsic_cutoff_radii_comparable
    x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hInv hShift hCenters
  change ‖stieltjesSpectralPoint u₂ v₂ - s₁‖ ≤ rb / 100 at hNear₂
  change ra ≤ (4 / 3 : ℝ) * rb at hRatio₁
  obtain ⟨hrb, -⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < rb at hrb
  obtain ⟨G, -, d, -, hG, -, hSrc, -, hTarget, -, hd, -, -, hDirD, -, hra, hκ, hScale, h10ra, -, -⟩ :=
    exists_dyson_source_exponential_annulus_frame x ht hv₁ hv₁ hMass₁ hMass₁ k₁ k₁ hBand₁ hBand₁
      hP hInv (by simp; positivity) (by simp)
  change 0 < ra at hra; change 0 < κ at hκ; change κ * ra ^ 2 / 2 = ε at hScale
  have hFMeas : Measurable F := measurable_dysonUndampedSignedGraphResiduePhaseKernel x t a W Z s₁ z₀ e f
  -- Piece 1a: `Ioo 0 ε ×ˢ Ioo 0 ε`
  have h1a : IntegrableOn F (Ioo 0 ε ×ˢ Ioo 0 ε) (volume.prod volume) ∧
      (∫ p in Ioo 0 ε ×ˢ Ioo 0 ε, ‖F p‖ ∂volume.prod volume) ≤ 36000 := by
    have hDom (p : ℝ × ℝ) (hp : p ∈ Ioo 0 (κ * ra ^ 2 / 2) ×ˢ Ioo 0 (κ * ra ^ 2 / 2)) :
        ‖F p‖ ≤ (4 / rb) * dysonSteepPhaseUnsquaredPair x t a a W Z s₁ s₁ p := by
      have hp1 : 0 < p.1 := hp.1.1; have hp2 : 0 < p.2 := hp.2.1
      have hp1Le : p.1 ≤ ε := hScale ▸ hp.1.2.le; have hp2Le : p.2 ≤ ε := hScale ▸ hp.2.2.le
      let w := positiveCurveExtension W s₁ p.1; let v := positiveCurveExtension Z s₁ p.2
      have hWAct : finiteDysonPhase t a x w = finiteDysonPhase t a x s₁ - (p.1 : ℂ) := by
        dsimp only [w]; rw [positiveCurveExtension_of_pos W s₁ hp1]; exact hWPhase ⟨p.1, hp1⟩
      have hZAct : finiteDysonPhase t a x v = finiteDysonPhase t a x s₁ + (p.2 : ℂ) := by
        dsimp only [v]; rw [positiveCurveExtension_of_pos Z s₁ hp2]; exact hZPhase ⟨p.2, hp2⟩
      have hwU : 0 < w.im := by dsimp only [w]; rw [positiveCurveExtension_of_pos W s₁ hp1]; exact hWUpper _
      have hvU : 0 < v.im := by dsimp only [v]; rw [positiveCurveExtension_of_pos Z s₁ hp2]; exact hZUpper _
      have hwDist := dyson_small_phase_point_norm_sub_saddle_le_eight_sevenths_radius x ht hv₁ hMass₁ k₁
        hBand₁ hP (Or.inr rfl) hp1.le hp1Le hwU (by simpa only [neg_one_mul, Complex.ofReal_neg, sub_eq_add_neg] using hWAct)
      have hvDist := dyson_small_phase_point_norm_sub_saddle_le_eight_sevenths_radius x ht hv₁ hMass₁ k₁
        hBand₁ hP (Or.inl rfl) hp2.le hp2Le hvU (by simpa only [one_mul] using hZAct)
      have hGapW : rb / 2 ≤ (dysonConjugateIf e w).re - z₀.re := by
        have h := dyson_ten_cutoff_real_gap hra hrb hNear₂ hRatio₁ hz₀Re hwDist
        cases e <;> simpa only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true, Complex.conj_re] using h
      have hGapV : rb / 2 ≤ (dysonConjugateIf f v).re - z₀.re := by
        have h := dyson_ten_cutoff_real_gap hra hrb hNear₂ hRatio₁ hz₀Re hvDist
        cases f <;> simpa only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true, Complex.conj_re] using h
      have hExp : ‖Complex.exp (finiteDysonPhase t a x (dysonConjugateIf e w) -
          finiteDysonPhase t a x (dysonConjugateIf f v))‖ ≤ 1 := by
        rw [Complex.norm_exp, Complex.sub_re,
          re_finiteDysonPhase_dysonConjugateIf_of_upper x t a hwU e,
          re_finiteDysonPhase_dysonConjugateIf_of_upper x t a hvU f, hWAct, hZAct]
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
        exact Real.exp_le_one_iff.mpr (by linarith only [hp1, hp2])
      have hVelCut := norm_velocity_rationalArmLogCut_div_sq_le (half_pos hrb) hGapW hGapV
        (a := dysonConjugateIf e (-(deriv (finiteDysonPhase t a x) w)⁻¹))
        (b := dysonConjugateIf f ((deriv (finiteDysonPhase t a x) v)⁻¹))
      have hDistS : ‖w - v‖ ≤ ‖dysonConjugateIf e w - dysonConjugateIf f v‖ :=
        norm_sub_le_signed_sub_of_upper hwU hvU e f
      have hWVPos : 0 < ‖w - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun he => by
        have h := congrArg (fun z => (finiteDysonPhase t a x z).re) he
        rw [hWAct, hZAct] at h; simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] at h
        linarith only [h, hp1, hp2])
      have hFRew : ‖F p‖ = ‖Complex.exp (finiteDysonPhase t a x (dysonConjugateIf e w) -
          finiteDysonPhase t a x (dysonConjugateIf f v))‖ *
          ‖dysonConjugateIf e (-(deriv (finiteDysonPhase t a x) w)⁻¹) *
            dysonConjugateIf f ((deriv (finiteDysonPhase t a x) v)⁻¹) *
            rationalArmLogCut (dysonConjugateIf e w) (dysonConjugateIf f v) z₀ /
            (dysonConjugateIf e w - dysonConjugateIf f v) ^ 2‖ := by
        dsimp only [F, dysonUndampedSignedGraphResiduePhaseKernel, dysonUndampedSignedGraphResiduePointKernel, w, v]
        simp only [norm_div, norm_mul, norm_pow]; ring
      rw [hFRew]
      have h1 := (mul_le_mul hExp hVelCut (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      simp only [norm_dysonConjugateIf, norm_neg] at h1
      have h2 : 2 * ‖(deriv (finiteDysonPhase t a x) w)⁻¹‖ * ‖(deriv (finiteDysonPhase t a x) v)⁻¹‖ /
          (rb / 2 * ‖dysonConjugateIf e w - dysonConjugateIf f v‖) ≤
          2 * ‖(deriv (finiteDysonPhase t a x) w)⁻¹‖ * ‖(deriv (finiteDysonPhase t a x) v)⁻¹‖ /
          (rb / 2 * ‖w - v‖) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos (half_pos hrb) hWVPos)
          (mul_le_mul_of_nonneg_left hDistS (half_pos hrb).le)
      exact (h1.trans h2).trans_eq (by dsimp only [dysonSteepPhaseUnsquaredPair, w, v]; ring)
    obtain ⟨hI, hB⟩ := dyson_small_phase_unsquared_pair_dom_integrable_integral_norm_le x ht hv₁ hv₁
      hMass₁ hMass₁ k₁ k₁ hBand₁Strict hBand₁Strict G G hG hG hSrc hSrc hTarget hTarget
      hd (by rw [sub_self, norm_zero]; norm_num) (by rw [hd]; norm_num) hκ hDirD hDirD
      hra ((by linarith only [hra] : ra ≤ 10 * ra).trans h10ra) ((by linarith only [hra] : ra ≤ 10 * ra).trans h10ra)
      (by rw [sub_self, norm_zero]; exact hra.le) W Z hWUpper hZUpper hWPhase hZPhase
      (by positivity : 0 ≤ 4 / rb) hFMeas.aestronglyMeasurable hDom
    rw [hScale] at hI hB
    refine ⟨hI, hB.trans ?_⟩
    have hCancel : 6750 * (4 / rb) * ra ≤ 36000 := by
      rw [show 6750 * (4 / rb) * ra = 27000 * ra / rb by ring, div_le_iff₀ hrb]; linarith only [hRatio₁]
    exact hCancel
  -- Piece 1b: `Ioo ε (100 * ε) ×ˢ Ioo 0 ε`
  have h1b : IntegrableOn F (Ioo ε (100 * ε) ×ˢ Ioo 0 ε) (volume.prod volume) ∧
      (∫ p in Ioo ε (100 * ε) ×ˢ Ioo 0 ε, ‖F p‖ ∂volume.prod volume) ≤ (10 ^ 10 : ℝ) * Real.log P := by
    have hdU : ‖d‖ ≤ (8 / 7 : ℝ) := by rw [hd]; norm_num
    have hIdU : ‖I * d‖ ≤ (8 / 7 : ℝ) := by simpa only [norm_mul, norm_I, one_mul] using hdU
    have hScale100 : κ * (10 * ra) ^ 2 / 2 = 100 * ε := by nlinarith only [hScale]
    have hDirAsc : dysonSaddleHessian x u₁ v₁ * (I * d) ^ 2 = (((1 : ℝ) * κ : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq]; rw [show dysonSaddleHessian x u₁ v₁ * (-1 * d ^ 2) =
        -(dysonSaddleHessian x u₁ v₁ * d ^ 2) by ring, hDirD]; simp [κ]
    obtain ⟨ε₁, hε₁, hRay₁⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₁ hMass₁ k₁
      hBand₁Strict (Or.inr rfl) hG hSrc hTarget hκ
      (by simpa only [neg_one_mul, Complex.ofReal_neg] using hDirD) hdU (by positivity) h10ra
      (by positivity : 0 < 100 * ε) hScale100.ge W hWUpper
      (fun q => by simpa only [Complex.ofReal_neg, Complex.ofReal_one, mul_neg_one, sub_eq_add_neg] using hWPhase q)
    obtain ⟨ε₂, hε₂, hRay₂⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₁ hMass₁ k₁
      hBand₁Strict (Or.inl rfl) hG hSrc hTarget hκ hDirAsc hIdU hra.le
      ((by linarith only [hra] : ra ≤ 10 * ra).trans h10ra) hε hScale.ge Z hZUpper
      (fun q => by simpa only [Complex.ofReal_one, mul_one] using hZPhase q)
    obtain ⟨sig₁, hBind₁⟩ := exists_signed_interval_quadratic_ray hκ (by positivity : 0 < 10 * ra) W s₁ G d hε₁
      (hScale100 ▸ hRay₁)
    obtain ⟨sig₂, hBind₂⟩ := exists_signed_interval_quadratic_ray hκ hra Z s₁ G (I * d) hε₂
      (hScale ▸ hRay₂)
    let S := signedAnnulus ra (10 * ra) sig₁ ×ˢ morseSignedOpenInterval ra sig₂
    let M₀ : ℝ := 54000 * C / ra ^ 2
    have hC0 : 0 ≤ C := by linarith only [(dysonNearFarLogConstant_bounds hP2).1]
    have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
    have hSubAnn : signedAnnulus ra (10 * ra) sig₁ ⊆ morseSignedOpenInterval (10 * ra) sig₁ := by
      intro p hp; cases sig₁
      · simp only [signedAnnulus, morseSignedOpenInterval, Bool.false_eq_true, if_false, mem_Ioo] at hp ⊢
        exact ⟨hp.1, hp.2.trans (by linarith only [hra])⟩
      · simp only [signedAnnulus, morseSignedOpenInterval, if_true, mem_Ioo] at hp ⊢
        exact ⟨hra.trans hp.1, hp.2⟩
    have hVolS : (volume.prod volume) S = ENNReal.ofReal (9 * ra ^ 2) := by
      dsimp only [S]; rw [Measure.prod_prod]
      have h1 : volume (signedAnnulus ra (10 * ra) sig₁) = ENNReal.ofReal (9 * ra) := by
        cases sig₁ <;> simp only [signedAnnulus, Bool.false_eq_true, if_false, if_true, Real.volume_Ioo] <;>
          congr 1 <;> ring
      have h2 : volume (morseSignedOpenInterval ra sig₂) = ENNReal.ofReal ra := by
        cases sig₂ <;> simp only [morseSignedOpenInterval, Bool.false_eq_true, if_false, if_true, Real.volume_Ioo] <;>
          congr 1 <;> ring
      rw [h1, h2, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hJI : IntegrableOn (fun _ : ℝ × ℝ => (M₀ : ℂ)) S (volume.prod volume) :=
      integrableOn_const (by rw [hVolS]; exact ENNReal.ofReal_ne_top)
    have hJB : (∫ _ in S, ‖(M₀ : ℂ)‖ ∂volume.prod volume) ≤ (10 ^ 10 : ℝ) * Real.log P := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hVolS, ENNReal.toReal_ofReal (by positivity),
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM₀]
      have hCancel : 9 * ra ^ 2 * M₀ = 486000 * C := by dsimp only [M₀]; field_simp [hra.ne']; ring
      rw [hCancel]
      have hCup : C ≤ 10000 * Real.log P := (dysonNearFarLogConstant_bounds hP2).2
      linarith only [hCup, hLog]
    have hJacMeas : Measurable (fun p : ℝ × ℝ => |(κ * p.1) * (κ * p.2)| •
        F (twoParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ) p)) := by
      have hMap : Measurable (twoParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ)) := by
        unfold twoParameterMap dysonRadialPhaseParameter; fun_prop
      exact ((measurable_const.mul measurable_fst).mul (measurable_const.mul measurable_snd)).abs.smul
        (hFMeas.comp hMap)
    have hPt (p : ℝ × ℝ) (hp : p ∈ S) :
        ‖|(κ * p.1) * (κ * p.2)| • F (twoParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ) p)‖ ≤
          ‖(M₀ : ℂ)‖ := by
      have hp1M : p.1 ∈ morseSignedOpenInterval (10 * ra) sig₁ := hSubAnn hp.1
      have hp1Lo : ra ≤ |p.1| := by
        have h1 := hp.1; cases sig₁
        · simp only [signedAnnulus, Bool.false_eq_true, if_false, mem_Ioo] at h1
          rw [abs_of_neg (by linarith only [h1.2, hra])]; linarith only [h1.2]
        · simp only [signedAnnulus, if_true, mem_Ioo] at h1
          rw [abs_of_pos (hra.trans h1.1)]; exact h1.1.le
      have hp1Hi : |p.1| ≤ 10 * ra := abs_le.mpr (morseSignedOpenInterval_subset_Icc (by positivity) sig₁ hp1M)
      have hp2Hi : |p.2| ≤ ra := abs_le.mpr (morseSignedOpenInterval_subset_Icc hra.le sig₂ hp.2)
      have hp1Ne : p.1 ≠ 0 := by intro h; rw [h, abs_zero] at hp1Lo; linarith only [hp1Lo, hra]
      have hp2Ne : p.2 ≠ 0 := by
        have h2 := hp.2; cases sig₂
        · exact (show p.2 < 0 from h2.2).ne
        · exact (show 0 < p.2 from h2.1).ne'
      have hq1Pos : 0 < κ * p.1 ^ 2 / 2 := by positivity
      have hq2Pos : 0 < κ * p.2 ^ 2 / 2 := by positivity
      have hq1Le : κ * p.1 ^ 2 / 2 ≤ 100 * ε := by
        have hSq : p.1 ^ 2 ≤ (10 * ra) ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg p.1) hp1Hi 2
        rw [← hScale100]; nlinarith only [hSq, hκ]
      have hq2Le : κ * p.2 ^ 2 / 2 ≤ ε := by
        have hSq : p.2 ^ 2 ≤ ra ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg p.2) hp2Hi 2
        rw [← hScale]; nlinarith only [hSq, hκ]
      have hWBind : positiveCurveExtension W s₁ (κ * p.1 ^ 2 / 2) = dysonMorseRay G d p.1 := hBind₁ p.1 hp1M
      have hZBind : positiveCurveExtension Z s₁ (κ * p.2 ^ 2 / 2) = dysonMorseRay G (I * d) p.2 := hBind₂ p.2 hp.2
      let w := dysonMorseRay G d p.1; let v := dysonMorseRay G (I * d) p.2
      have hWAct : finiteDysonPhase t a x w = finiteDysonPhase t a x s₁ - ((κ * p.1 ^ 2 / 2 : ℝ) : ℂ) := by
        dsimp only [w]; rw [← hWBind, positiveCurveExtension_of_pos W s₁ hq1Pos]; exact hWPhase ⟨κ * p.1 ^ 2 / 2, hq1Pos⟩
      have hZAct : finiteDysonPhase t a x v = finiteDysonPhase t a x s₁ + ((κ * p.2 ^ 2 / 2 : ℝ) : ℂ) := by
        dsimp only [v]; rw [← hZBind, positiveCurveExtension_of_pos Z s₁ hq2Pos]; exact hZPhase ⟨κ * p.2 ^ 2 / 2, hq2Pos⟩
      have hwU : 0 < w.im := by dsimp only [w]; rw [← hWBind, positiveCurveExtension_of_pos W s₁ hq1Pos]; exact hWUpper _
      have hvU : 0 < v.im := by dsimp only [v]; rw [← hZBind, positiveCurveExtension_of_pos Z s₁ hq2Pos]; exact hZUpper _
      have hV1 := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₁ hMass₁ G hG hSrc hTarget
        hdU h10ra hp1Hi hκ (Or.inr rfl) (by simpa only [neg_one_mul, Complex.ofReal_neg] using hDirD) hp1Ne
      have hV2 := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₁ hMass₁ G hG hSrc hTarget
        hIdU h10ra (hp2Hi.trans (by linarith only [hra])) hκ (Or.inl rfl) hDirAsc hp2Ne
      obtain ⟨v1, hv1', hv1B⟩ := dysonMorseRay_derivative_bound x ht hv₁ hMass₁ G hG hSrc hTarget hdU h10ra hp1Hi
      obtain ⟨v2, hv2', hv2B⟩ := dysonMorseRay_derivative_bound x ht hv₁ hMass₁ G hG hSrc hTarget hIdU h10ra
        (hp2Hi.trans (by linarith only [hra]))
      have hVel : ‖deriv (dysonMorseRay G d) p.1‖ * ‖deriv (dysonMorseRay G (I * d)) p.2‖ ≤ 9 := by
        rw [hv1'.deriv, hv2'.deriv]; nlinarith only [hv1B, hv2B, norm_nonneg v1, norm_nonneg v2]
      have hSep := dyson_morse_two_chart_annulus_core_separation x ht hv₁ hv₁ hMass₁ hMass₁ G G hG hG
        hSrc hSrc hTarget hTarget hd (by rw [sub_self, norm_zero]; norm_num) hdU hra h10ra h10ra
        (by rw [sub_self, norm_zero]; positivity) hp1Lo hp1Hi hp2Hi
      have hSepS : ra / 3 ≤ ‖dysonConjugateIf e w - dysonConjugateIf f v‖ :=
        hSep.trans (norm_sub_le_signed_sub_of_upper hwU hvU e f)
      have hHW := dyson_band_global_steep_branch_height_lower_bound_of_phase x ht hv₁ hMass₁ k₁ hBand₁Strict
        (Or.inr rfl) W hWUpper (fun q => by rw [hWPhase]; push_cast; ring) ⟨κ * p.1 ^ 2 / 2, hq1Pos⟩
      have hHalfW : Real.sqrt t / 8 * Real.exp (-4 * (κ * p.1 ^ 2 / 2)) ≤ w.im := by
        dsimp only [w]; rw [← hWBind, positiveCurveExtension_of_pos W s₁ hq1Pos]
        have h := mul_nonneg (Real.sqrt_nonneg t) (Real.exp_nonneg (-4 * (κ * p.1 ^ 2 / 2))); nlinarith only [hHW, h]
      have hCut := dyson_hundred_endpoint_undamped_cut_le x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
        hP hN hT hInv hA hAP hX ha hb hShift hz₀ hz₀Im hz₀Phase hq1Pos hHalfW hWAct hq2Pos hq2Le hvU hZAct e f
      have hCut600 : ‖rationalArmLogCut (dysonConjugateIf e w) (dysonConjugateIf f v) z₀‖ ≤ 600 * C := by
        nlinarith only [hCut, hq1Le, h100ε, hC0]
      have hExp : ‖Complex.exp (finiteDysonPhase t a x (dysonConjugateIf e w) -
          finiteDysonPhase t a x (dysonConjugateIf f v))‖ ≤ 1 := by
        rw [Complex.norm_exp, Complex.sub_re,
          re_finiteDysonPhase_dysonConjugateIf_of_upper x t a hwU e,
          re_finiteDysonPhase_dysonConjugateIf_of_upper x t a hvU f, hWAct, hZAct]
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
        exact Real.exp_le_one_iff.mpr (by linarith only [hq1Pos, hq2Pos])
      have hLHS : ‖|(κ * p.1) * (κ * p.2)| •
          F (twoParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ) p)‖ =
          (‖deriv (dysonMorseRay G d) p.1‖ * ‖deriv (dysonMorseRay G (I * d)) p.2‖) *
            ‖Complex.exp (finiteDysonPhase t a x (dysonConjugateIf e w) -
              finiteDysonPhase t a x (dysonConjugateIf f v))‖ *
            ‖rationalArmLogCut (dysonConjugateIf e w) (dysonConjugateIf f v) z₀‖ /
            ‖dysonConjugateIf e w - dysonConjugateIf f v‖ ^ 2 := by
        dsimp only [F, twoParameterMap, Prod.map, dysonUndampedSignedGraphResiduePhaseKernel,
          dysonUndampedSignedGraphResiduePointKernel, dysonRadialPhaseParameter]
        rw [hWBind, hZBind]
        simp only [norm_smul, Real.norm_eq_abs, abs_abs, norm_div, norm_pow, norm_mul,
          norm_dysonConjugateIf, norm_neg, hV1, hV2, abs_mul, abs_of_pos hκ]
        dsimp only [w, v]; ring
      rw [hLHS, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM₀]
      have hNum : (‖deriv (dysonMorseRay G d) p.1‖ * ‖deriv (dysonMorseRay G (I * d)) p.2‖) *
          ‖Complex.exp (finiteDysonPhase t a x (dysonConjugateIf e w) -
            finiteDysonPhase t a x (dysonConjugateIf f v))‖ *
          ‖rationalArmLogCut (dysonConjugateIf e w) (dysonConjugateIf f v) z₀‖ ≤ 9 * 1 * (600 * C) :=
        mul_le_mul (mul_le_mul hVel hExp (norm_nonneg _) (by norm_num)) hCut600 (norm_nonneg _) (by norm_num)
      have hDen : (ra / 3) ^ 2 ≤ ‖dysonConjugateIf e w - dysonConjugateIf f v‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hSepS 2
      have hDiv := div_le_div₀ (by positivity) hNum (by positivity) hDen
      have hEq : 9 * 1 * (600 * C) / (ra / 3) ^ 2 = 48600 * C / ra ^ 2 := by
        field_simp [hra.ne']; ring
      exact hDiv.trans (hEq.le.trans (div_le_div_of_nonneg_right (by linarith only [hC0]) (sq_nonneg ra)))
    obtain ⟨hI, hB⟩ := twoParameter_image_integrable_norm_le_of_dom
      (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ) (fun p => κ * p) (fun p => κ * p)
      (measurableSet_signedAnnulus ra (10 * ra) sig₁) (measurableSet_morseSignedOpenInterval ra sig₂)
      (fun p _ => hasDerivAt_dysonRadialPhaseParameter κ p) (fun p _ => hasDerivAt_dysonRadialPhaseParameter κ p)
      (injOn_dysonRadialPhaseParameter_signedAnnulus hκ hra sig₁) (injOn_dysonRadialPhaseParameter_signed hκ sig₂)
      F (fun _ => (M₀ : ℂ)) hJI hJB hJacMeas.aestronglyMeasurable hPt
    rw [image_dysonRadialPhaseParameter_signedAnnulus hκ hra (by linarith only [hra]) sig₁,
      image_dysonRadialPhaseParameter_signed hκ hra sig₂, hScale100, hScale] at hI hB
    exact ⟨hI, hB⟩
  -- Piece 1c: `Ioi (100 * ε) ×ˢ Ioo 0 ε`
  have h1c := dyson_undamped_core_far_strip_of_cut_bound x ht hv₁ hMass₁ k₁ hBand₁ hP hN hT hInv hA hAP hX ha
    W Z hWUpper hZUpper hWPhase hZPhase z₀ e f (fun q _ r hrLt => by
      have hHW := dyson_band_global_steep_branch_height_lower_bound_of_phase x ht hv₁ hMass₁ k₁ hBand₁Strict
        (Or.inr rfl) W hWUpper (fun q' => by rw [hWPhase]; push_cast; ring) q
      have hHalfW : Real.sqrt t / 8 * Real.exp (-4 * q.val) ≤ (W q).im := by
        have h := mul_nonneg (Real.sqrt_nonneg t) (Real.exp_nonneg (-4 * q.val)); nlinarith only [hHW, h]
      exact dyson_hundred_endpoint_undamped_cut_le x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
        hP hN hT hInv hA hAP hX ha hb hShift hz₀ hz₀Im hz₀Phase q.prop hHalfW (hWPhase q)
        r.prop hrLt.le (hZUpper r) (hZPhase r) e f)
  obtain ⟨hAllI, hAllB⟩ := integrableOn_Ioi_of_three_pieces hε (by linarith only [hε] : ε < 100 * ε)
    (Ioo 0 ε) measurableSet_Ioo F h1a.1 h1b.1 h1c.1 h1a.2 h1b.2 h1c.2
  refine ⟨hAllI, hAllB.trans ?_⟩
  have hL18 : Real.log P ≤ (Real.log P) ^ 8 := le_self_pow₀ hLog (by norm_num)
  nlinarith only [hLog8, hL18]

private theorem dyson_undamped_core_remote_full_strip_bound {m : ℕ}
    (x : Fin (m + 1) → ℝ) {t u₁ v₁ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (k₁ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P)
    (W Z : C(Ioi (0 : ℝ), ℂ)) (hWUpper : ∀ q, 0 < (W q).im) (hZUpper : ∀ r, 0 < (Z r).im)
    (hWPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) - (q.val : ℂ))
    (hZPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z r) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) + (r.val : ℂ))
    {B_re : ℝ} (hWRe : ∀ q, |(W q).re| ≤ B_re)
    {z_rem : ℂ} (hRemRe : z_rem.re ≤ -(max B_re (3 * P) + max 1 (10 * dysonResidueRadialCutoff x u₁ v₁ P) + 1))
    (hRemIm : |z_rem.im| ≤ 1 / 4) (e f : Bool) :
    let F := dysonUndampedSignedGraphResiduePhaseKernel x t (dysonGraphEdge t x u₁ v₁)
      W Z (stieltjesSpectralPoint u₁ v₁) z_rem e f
    IntegrableOn F (Ioi (0 : ℝ) ×ˢ Ioo 0 (P ^ 2)⁻¹) (volume.prod volume) ∧
      (∫ p in Ioi (0 : ℝ) ×ˢ Ioo 0 (P ^ 2)⁻¹, ‖F p‖ ∂volume.prod volume) ≤
        (2 * 10 ^ 30 : ℝ) * (Real.log P) ^ 8 := by
  intro F
  let a := dysonGraphEdge t x u₁ v₁
  let s₁ := stieltjesSpectralPoint u₁ v₁
  let ra := dysonResidueRadialCutoff x u₁ v₁ P
  let κ := ‖dysonSaddleHessian x u₁ v₁‖
  let ε := (P ^ 2)⁻¹
  let Rgap := max 1 (10 * ra)
  have hP0 : 0 < P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP, Real.exp_one_lt_d9])
  have hLog8 : 1 ≤ (Real.log P) ^ 8 := one_le_pow₀ hLog
  have hBand₁Strict := hBand₁.trans_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  obtain ⟨G, -, d, -, hG, -, hSrc, -, hTarget, -, hd, -, -, hDirD, -, hra, hκ, hScale, h10ra, -, -⟩ :=
    exists_dyson_source_exponential_annulus_frame x ht hv₁ hv₁ hMass₁ hMass₁ k₁ k₁ hBand₁ hBand₁
      hP hInv (by simp; positivity) (by simp)
  change 0 < ra at hra; change 0 < κ at hκ; change κ * ra ^ 2 / 2 = ε at hScale
  have hScale100 : κ * (10 * ra) ^ 2 / 2 = 100 * ε := by nlinarith only [hScale]
  have hRgapPos : 0 < Rgap := zero_lt_one.trans_le (le_max_left _ _)
  have hFMeas : Measurable F := measurable_dysonUndampedSignedGraphResiduePhaseKernel x t a W Z s₁ z_rem e f
  -- Piece 2a: `Ioo 0 (100 * ε) ×ˢ Ioo 0 ε ⊆ Ioo 0 (100 * ε) ×ˢ Ioo 0 (100 * ε)`
  have h2a : IntegrableOn F (Ioo 0 (100 * ε) ×ˢ Ioo 0 ε) (volume.prod volume) ∧
      (∫ p in Ioo 0 (100 * ε) ×ˢ Ioo 0 ε, ‖F p‖ ∂volume.prod volume) ≤ 13500 := by
    have hDom (p : ℝ × ℝ) (hp : p ∈ Ioo 0 (κ * (10 * ra) ^ 2 / 2) ×ˢ Ioo 0 (κ * (10 * ra) ^ 2 / 2)) :
        ‖F p‖ ≤ (2 / Rgap) * dysonSteepPhaseUnsquaredPair x t a a W Z s₁ s₁ p := by
      have hp1 : 0 < p.1 := hp.1.1; have hp2 : 0 < p.2 := hp.2.1
      have hp1Le : p.1 ≤ 100 * ε := hScale100 ▸ hp.1.2.le; have hp2Le : p.2 ≤ 100 * ε := hScale100 ▸ hp.2.2.le
      let w := positiveCurveExtension W s₁ p.1; let v := positiveCurveExtension Z s₁ p.2
      have hWAct : finiteDysonPhase t a x w = finiteDysonPhase t a x s₁ - (p.1 : ℂ) := by
        dsimp only [w]; rw [positiveCurveExtension_of_pos W s₁ hp1]; exact hWPhase ⟨p.1, hp1⟩
      have hZAct : finiteDysonPhase t a x v = finiteDysonPhase t a x s₁ + (p.2 : ℂ) := by
        dsimp only [v]; rw [positiveCurveExtension_of_pos Z s₁ hp2]; exact hZPhase ⟨p.2, hp2⟩
      have hwU : 0 < w.im := by dsimp only [w]; rw [positiveCurveExtension_of_pos W s₁ hp1]; exact hWUpper _
      have hvU : 0 < v.im := by dsimp only [v]; rw [positiveCurveExtension_of_pos Z s₁ hp2]; exact hZUpper _
      have hwNorm := norm_dyson_band_phase_point_le_three_commonCap x ht hv₁ hMass₁ k₁ hBand₁ hP hN hT hInv ha
        (σ := -1) (q := p.1) (Or.inr rfl) hp1.le hp1Le hwU
        (by simpa only [neg_one_mul, Complex.ofReal_neg, sub_eq_add_neg] using hWAct)
      have hvNorm := norm_dyson_band_phase_point_le_three_commonCap x ht hv₁ hMass₁ k₁ hBand₁ hP hN hT hInv ha
        (σ := 1) (q := p.2) (Or.inl rfl) hp2.le hp2Le hvU (by simpa only [one_mul] using hZAct)
      have hGapW : Rgap ≤ (dysonConjugateIf e w).re - z_rem.re := by
        have h1 := (abs_le.mp ((Complex.abs_re_le_norm w).trans hwNorm)).1
        have h2 : 3 * P ≤ max B_re (3 * P) := le_max_right _ _
        cases e <;> simp only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true, Complex.conj_re] <;>
          linarith only [h1, h2, hRemRe]
      have hGapV : Rgap ≤ (dysonConjugateIf f v).re - z_rem.re := by
        have h1 := (abs_le.mp ((Complex.abs_re_le_norm v).trans hvNorm)).1
        have h2 : 3 * P ≤ max B_re (3 * P) := le_max_right _ _
        cases f <;> simp only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true, Complex.conj_re] <;>
          linarith only [h1, h2, hRemRe]
      have hExp : ‖Complex.exp (finiteDysonPhase t a x (dysonConjugateIf e w) -
          finiteDysonPhase t a x (dysonConjugateIf f v))‖ ≤ 1 := by
        rw [Complex.norm_exp, Complex.sub_re,
          re_finiteDysonPhase_dysonConjugateIf_of_upper x t a hwU e,
          re_finiteDysonPhase_dysonConjugateIf_of_upper x t a hvU f, hWAct, hZAct]
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
        exact Real.exp_le_one_iff.mpr (by linarith only [hp1, hp2])
      have hVelCut := norm_velocity_rationalArmLogCut_div_sq_le hRgapPos hGapW hGapV
        (a := dysonConjugateIf e (-(deriv (finiteDysonPhase t a x) w)⁻¹))
        (b := dysonConjugateIf f ((deriv (finiteDysonPhase t a x) v)⁻¹))
      have hDistS : ‖w - v‖ ≤ ‖dysonConjugateIf e w - dysonConjugateIf f v‖ :=
        norm_sub_le_signed_sub_of_upper hwU hvU e f
      have hWVPos : 0 < ‖w - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun he => by
        have h := congrArg (fun z => (finiteDysonPhase t a x z).re) he
        rw [hWAct, hZAct] at h; simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] at h
        linarith only [h, hp1, hp2])
      have hFRew : ‖F p‖ = ‖Complex.exp (finiteDysonPhase t a x (dysonConjugateIf e w) -
          finiteDysonPhase t a x (dysonConjugateIf f v))‖ *
          ‖dysonConjugateIf e (-(deriv (finiteDysonPhase t a x) w)⁻¹) *
            dysonConjugateIf f ((deriv (finiteDysonPhase t a x) v)⁻¹) *
            rationalArmLogCut (dysonConjugateIf e w) (dysonConjugateIf f v) z_rem /
            (dysonConjugateIf e w - dysonConjugateIf f v) ^ 2‖ := by
        dsimp only [F, dysonUndampedSignedGraphResiduePhaseKernel, dysonUndampedSignedGraphResiduePointKernel, w, v]
        simp only [norm_div, norm_mul, norm_pow]; ring
      rw [hFRew]
      have h1 := (mul_le_mul hExp hVelCut (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      simp only [norm_dysonConjugateIf, norm_neg] at h1
      have h2 := div_le_div_of_nonneg_left
        (show 0 ≤ 2 * ‖(deriv (finiteDysonPhase t a x) w)⁻¹‖ * ‖(deriv (finiteDysonPhase t a x) v)⁻¹‖ by positivity)
        (mul_pos hRgapPos hWVPos) (mul_le_mul_of_nonneg_left hDistS hRgapPos.le)
      exact (h1.trans h2).trans_eq (by dsimp only [dysonSteepPhaseUnsquaredPair, w, v]; ring)
    obtain ⟨hI, hB⟩ := dyson_small_phase_unsquared_pair_dom_integrable_integral_norm_le x ht hv₁ hv₁
      hMass₁ hMass₁ k₁ k₁ hBand₁Strict hBand₁Strict G G hG hG hSrc hSrc hTarget hTarget
      hd (by rw [sub_self, norm_zero]; norm_num) (by rw [hd]; norm_num) hκ hDirD hDirD
      (by positivity : 0 < 10 * ra) h10ra h10ra (by rw [sub_self, norm_zero]; positivity)
      W Z hWUpper hZUpper hWPhase hZPhase (by positivity : 0 ≤ 2 / Rgap) hFMeas.aestronglyMeasurable hDom
    rw [hScale100] at hI hB
    have hSub : Ioo 0 (100 * ε) ×ˢ Ioo 0 ε ⊆ Ioo 0 (100 * ε) ×ˢ Ioo 0 (100 * ε) :=
      prod_mono subset_rfl (fun _ hr => ⟨hr.1, hr.2.trans (by linarith only [hε])⟩)
    refine ⟨hI.mono_set hSub, (setIntegral_mono_set hI.norm (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ hmem => hSub hmem)).trans ?_⟩
    refine hB.trans ?_
    have hR10 : 10 * ra ≤ Rgap := le_max_right _ _
    rw [show 6750 * (2 / Rgap) * (10 * ra) = 13500 * (10 * ra) / Rgap by ring, div_le_iff₀ hRgapPos]
    nlinarith only [hR10]
  -- Piece 2b: `Ioi (100 * ε) ×ˢ Ioo 0 ε`
  have h2b := dyson_undamped_core_far_strip_of_cut_bound x ht hv₁ hMass₁ k₁ hBand₁ hP hN hT hInv hA hAP hX ha
    W Z hWUpper hZUpper hWPhase hZPhase z_rem e f (fun q _ r hrLt => by
      have hLogDiff (z : ℂ) (hz : 1 ≤ z.re - z_rem.re) :
          ‖Complex.log (z - z_rem) - Complex.log (z - conj z_rem)‖ ≤ 1 / 2 := by
        have h1 := norm_complex_log_difference_le_of_re_ge zero_lt_one
          (by simpa only [Complex.sub_re] using hz : 1 ≤ (z - z_rem).re)
          (by simpa only [Complex.sub_re, Complex.conj_re] using hz : 1 ≤ (z - conj z_rem).re)
        have hId : (z - z_rem) - (z - conj z_rem) = conj z_rem - z_rem := by ring
        rw [hId, div_one, norm_conj_sub_self] at h1
        linarith only [h1, hRemIm]
      have hwRe : 1 ≤ (dysonConjugateIf e (W q)).re - z_rem.re := by
        have h1 := (abs_le.mp (hWRe q)).1
        have h2 : B_re ≤ max B_re (3 * P) := le_max_left _ _
        have h3 : 1 ≤ Rgap := le_max_left _ _
        cases e <;> simp only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true, Complex.conj_re] <;>
          linarith only [h1, h2, h3, hRemRe]
      have hvRe : 1 ≤ (dysonConjugateIf f (Z r)).re - z_rem.re := by
        have hvNorm := norm_dyson_band_phase_point_le_three_commonCap x ht hv₁ hMass₁ k₁ hBand₁ hP hN hT hInv ha
          (σ := 1) (q := r.val) (Or.inl rfl) r.prop.le (by linarith only [hrLt, hε]) (hZUpper r)
          (by simpa only [one_mul] using hZPhase r)
        have h1 := (abs_le.mp ((Complex.abs_re_le_norm (Z r)).trans hvNorm)).1
        have h2 : 3 * P ≤ max B_re (3 * P) := le_max_right _ _
        have h3 : 1 ≤ Rgap := le_max_left _ _
        cases f <;> simp only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true, Complex.conj_re] <;>
          linarith only [h1, h2, h3, hRemRe]
      have hCut1 : ‖rationalArmLogCut (dysonConjugateIf e (W q)) (dysonConjugateIf f (Z r)) z_rem‖ ≤ 1 := by
        rw [show rationalArmLogCut (dysonConjugateIf e (W q)) (dysonConjugateIf f (Z r)) z_rem =
          (Complex.log (dysonConjugateIf e (W q) - z_rem) - Complex.log (dysonConjugateIf e (W q) - conj z_rem)) -
            (Complex.log (dysonConjugateIf f (Z r) - z_rem) - Complex.log (dysonConjugateIf f (Z r) - conj z_rem))
          by unfold rationalArmLogCut; ring]
        exact (norm_sub_le _ _).trans (by linarith only [hLogDiff _ hwRe, hLogDiff _ hvRe])
      have hC := (dysonNearFarLogConstant_bounds hP2).1
      have hq0 : 0 < q.val := q.prop
      nlinarith only [hCut1, hC, hq0])
  obtain ⟨hAllI, hAllB⟩ := integrableOn_Ioi_of_two_pieces (by positivity : 0 < 100 * ε)
    (Ioo 0 ε) measurableSet_Ioo F h2a.1 h2b.1 h2a.2 h2b.2
  exact ⟨hAllI, hAllB.trans (by nlinarith only [hLog8])⟩

private theorem ae_ne_positiveCurveExtension_of_phase {n : ℕ} (x : Fin n → ℝ)
    {t a Q₁ Q₂ : ℝ} (W Z : C(Ioi (0 : ℝ), ℂ)) (s₁ s₂ : ℂ)
    (hWPhase : ∀ q, finiteDysonPhase t a x (W q) = finiteDysonPhase t a x s₁ - (q.val : ℂ)) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume).restrict (Ioo 0 Q₁ ×ˢ Ioo 0 Q₂),
      positiveCurveExtension W s₁ p.1 ≠ positiveCurveExtension Z s₂ p.2 := by
  let S := {p : ℝ × ℝ | p ∈ Ioo 0 Q₁ ×ˢ Ioo 0 Q₂ ∧
    positiveCurveExtension W s₁ p.1 = positiveCurveExtension Z s₂ p.2}
  have hSM : MeasurableSet S := by
    have hW := measurable_positiveComplexCurveExtension W s₁
    have hZ := measurable_positiveComplexCurveExtension Z s₂
    exact (measurableSet_Ioo.prod measurableSet_Ioo).inter
      (measurableSet_eq_fun (hW.comp measurable_fst) (hZ.comp measurable_snd))
  have hNull : (volume.prod volume) S = 0 := by
    rw [Measure.prod_apply_symm hSM]
    have hZero : (fun r : ℝ => (volume : Measure ℝ) ((fun q : ℝ => (q, r)) ⁻¹' S)) = fun _ => 0 := by
      funext r
      have hSub : ((fun q : ℝ => (q, r)) ⁻¹' S).Subsingleton := by
        intro q₁ hq₁ q₂ hq₂
        have h1 := hq₁.2; have h2 := hq₂.2
        rw [positiveCurveExtension_of_pos W s₁ hq₁.1.1.1] at h1
        rw [positiveCurveExtension_of_pos W s₁ hq₂.1.1.1] at h2
        have hPh := congrArg (fun z => (finiteDysonPhase t a x z).re) (h1.trans h2.symm)
        dsimp only at hPh
        rw [hWPhase ⟨q₁, hq₁.1.1.1⟩, hWPhase ⟨q₂, hq₂.1.1.1⟩] at hPh
        simp only [Complex.sub_re, Complex.ofReal_re] at hPh
        linarith only [hPh]
      exact hSub.countable.measure_zero volume
    rw [hZero, lintegral_zero]
  rw [ae_iff, Measure.restrict_apply' (measurableSet_Ioo.prod measurableSet_Ioo)]
  have hSubS : {p : ℝ × ℝ | ¬positiveCurveExtension W s₁ p.1 ≠ positiveCurveExtension Z s₂ p.2} ∩
      (Ioo 0 Q₁ ×ˢ Ioo 0 Q₂) ⊆ S := fun p hp => ⟨hp.2, not_not.mp hp.1⟩
  exact measure_mono_null hSubS hNull

private theorem dyson_damped_core_cutoff_full_strip_bound {m : ℕ}
    (x : Fin (m + 1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im -
      Real.pi * ((k₂ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| = (10000 * P ^ 10)⁻¹)
    (hOrder : dysonGraphEdge t x u₂ v₂ < dysonGraphEdge t x u₁ v₁)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁‖ ≤
      8 * P * |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂|)
    (W Z : C(Ioi (0 : ℝ), ℂ)) (hWUpper : ∀ q, 0 < (W q).im) (hZUpper : ∀ r, 0 < (Z r).im)
    (hWPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) - (q.val : ℂ))
    (hZPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) + (r.val : ℂ))
    {w₀ : ℂ} (hw₀ : 0 < w₀.im) (hw₀Im : Real.sqrt t / 8 ≤ w₀.im)
    (hw₀Re : w₀.re ≤ u₁ - (5 / 2 : ℝ) * dysonResidueRadialCutoff x u₁ v₁ P)
    (hw₀Phase : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x w₀ =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        (((100 * (P ^ 2)⁻¹ : ℝ) : ℂ)))
    (e f : Bool) :
    let F := dysonDampedSignedGraphResiduePhaseKernel x t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) W Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) w₀ e f
    IntegrableOn F (Ioi (0 : ℝ) ×ˢ Ioo 0 (P ^ 2)⁻¹) (volume.prod volume) ∧
      (∫ p in Ioi (0 : ℝ) ×ˢ Ioo 0 (P ^ 2)⁻¹, ‖F p‖ ∂volume.prod volume) ≤
        (10 ^ 29 : ℝ) * (Real.log P) ^ 5 := by
  intro F
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let δ := (a - b) / t
  let s₁ := stieltjesSpectralPoint u₁ v₁
  let s₂ := stieltjesSpectralPoint u₂ v₂
  let C₀ := (finiteDysonPhase t a x s₁).re - (finiteDysonPhase t b x s₂).re - δ * (a + b) / 2
  let ra := dysonResidueRadialCutoff x u₁ v₁ P
  let rb := dysonResidueRadialCutoff x u₂ v₂ P
  let κ := ‖dysonSaddleHessian x u₁ v₁‖
  let ε := (P ^ 2)⁻¹
  let C := dysonNearFarLogConstant P
  have hP0 : 0 < P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hδ : 0 < δ := div_pos (sub_pos.mpr hOrder) ht
  have h100ε : 100 * ε ≤ 1 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000000) hP 2
    rw [show 100 * ε = 100 / P ^ 2 by dsimp only [ε]; ring, div_le_one (by positivity)]; linarith only [h]
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP, Real.exp_one_lt_d9])
  have hLog5 : 1 ≤ (Real.log P) ^ 5 := one_le_pow₀ hLog
  have hBand₁Strict := hBand₁.trans_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  have hBand₂Strict := hBand₂.trans_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  obtain ⟨hNear₁, -, -, hRatio₂, -, -⟩ := dyson_mixed_intrinsic_cutoff_radii_comparable
    x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hInv hShift.le hCenters
  change ‖s₂ - s₁‖ ≤ ra / 100 at hNear₁
  change rb ≤ (4 / 3 : ℝ) * ra at hRatio₂
  obtain ⟨hrb, -⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < rb at hrb
  obtain ⟨G₁, G₂, d, eDir, hG₁, hG₂, hSrc₁, hSrc₂, hTarget₁, hTarget₂, hd, hNearD, heDir, hDir₁, hDir₂,
    hra, hκ, hScale, h10ra₁, h10ra₂, hCentRa⟩ :=
    exists_dyson_source_exponential_annulus_frame x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
      hP hInv hShift.le hCenters
  change 0 < ra at hra; change 0 < κ at hκ; change κ * ra ^ 2 / 2 = ε at hScale
  have hw₀ReU : w₀.re ≤ u₁ := by linarith only [hw₀Re, hra]
  have hGauge : Real.exp C₀ * Real.exp (δ * w₀.re) ≤ 3 :=
    dyson_left_endpoint_exponential_cut_gauge_le_three x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl k₁ hBand₁
      hP hN hT hInv ha hb hShift.le hOrder hw₀ReU
  have hFMeas : Measurable F := measurable_dysonDampedSignedGraphResiduePhaseKernel x t a b W Z s₁ s₂ w₀ e f
  -- Piece 3a: `Ioo 0 ε ×ˢ Ioo 0 ε`
  have h3a : IntegrableOn F (Ioo 0 ε ×ˢ Ioo 0 ε) (volume.prod volume) ∧
      (∫ p in Ioo 0 ε ×ˢ Ioo 0 ε, ‖F p‖ ∂volume.prod volume) ≤ 200000 := by
    let K := dysonSteepPhaseUnsquaredPair x t a b W Z s₁ s₂
    obtain ⟨hK, hKB⟩ := dyson_small_phase_unsquared_pair_integrable_integral_le x ht hv₁ hv₂
      hMass₁ hMass₂ k₁ k₂ hBand₁Strict hBand₂Strict G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂
      hd hNearD heDir hκ hDir₁ hDir₂ hra
      ((by linarith only [hra] : ra ≤ 10 * ra).trans h10ra₁)
      ((by linarith only [hra] : ra ≤ 10 * ra).trans h10ra₂)
      (hCentRa.trans (by linarith only [hra])) W Z hWUpper hZUpper hWPhase hZPhase
    rw [hScale] at hK hKB
    have hDomAE : ∀ᵐ p ∂(volume.prod volume).restrict (Ioo 0 ε ×ˢ Ioo 0 ε),
        ‖F p‖ ≤ (6 * Real.pi / ra) * K p := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo),
        ae_ne_positiveCurveExtension_of_phase x W Z s₁ s₂ hWPhase] with p hp hNe
      have hp1 : 0 < p.1 := hp.1.1; have hp2 : 0 < p.2 := hp.2.1
      have hp1Le : p.1 ≤ ε := hp.1.2.le; have hp2Le : p.2 ≤ ε := hp.2.2.le
      let w := positiveCurveExtension W s₁ p.1; let v := positiveCurveExtension Z s₂ p.2
      have hWAct : finiteDysonPhase t a x w = finiteDysonPhase t a x s₁ - (p.1 : ℂ) := by
        dsimp only [w]; rw [positiveCurveExtension_of_pos W s₁ hp1]; exact hWPhase ⟨p.1, hp1⟩
      have hZAct : finiteDysonPhase t b x v = finiteDysonPhase t b x s₂ + (p.2 : ℂ) := by
        dsimp only [v]; rw [positiveCurveExtension_of_pos Z s₂ hp2]; exact hZPhase ⟨p.2, hp2⟩
      have hwU : 0 < w.im := by dsimp only [w]; rw [positiveCurveExtension_of_pos W s₁ hp1]; exact hWUpper _
      have hvU : 0 < v.im := by dsimp only [v]; rw [positiveCurveExtension_of_pos Z s₂ hp2]; exact hZUpper _
      have hwDist := dyson_small_phase_point_norm_sub_saddle_le_eight_sevenths_radius x ht hv₁ hMass₁ k₁
        hBand₁ hP (Or.inr rfl) hp1.le hp1Le hwU (by simpa only [neg_one_mul, Complex.ofReal_neg, sub_eq_add_neg] using hWAct)
      have hvDist := dyson_small_phase_point_norm_sub_saddle_le_eight_sevenths_radius x ht hv₂ hMass₂ k₂
        hBand₂ hP (Or.inl rfl) hp2.le hp2Le hvU (by simpa only [one_mul] using hZAct)
      have hGapW : ra / 2 ≤ (dysonConjugateIf e w).re - w₀.re := by
        have h := dyson_ten_cutoff_real_gap hra hra (by rw [sub_self, norm_zero]; positivity)
          (by linarith only [hra]) hw₀Re hwDist
        cases e <;> simpa only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true, Complex.conj_re] using h
      have hGapV : ra / 2 ≤ (dysonConjugateIf f v).re - w₀.re := by
        have h := dyson_ten_cutoff_real_gap hrb hra (by simpa only [norm_sub_rev] using hNear₁)
          hRatio₂ hw₀Re hvDist
        cases f <;> simpa only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true, Complex.conj_re] using h
      let sw := dysonConjugateIf e w; let sv := dysonConjugateIf f v
      have hShiftRe : ((finiteDysonPhase t a x sw - ((δ * (a + b) / 2 : ℝ) : ℂ)) -
          finiteDysonPhase t b x sv).re = C₀ - p.1 - p.2 := by
        simp only [Complex.sub_re, Complex.ofReal_re]
        rw [re_finiteDysonPhase_dysonConjugateIf_of_upper x t a hwU e,
          re_finiteDysonPhase_dysonConjugateIf_of_upper x t b hvU f, hWAct, hZAct]
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, C₀]; ring
      have hPt := norm_damped_phase_cut_le_unsquared_pair hp1.le hp2.le hδ (half_pos hra) hw₀.le
        hGapW hGapV hGauge hShiftRe
      have hDistS : ‖w - v‖ ≤ ‖sw - sv‖ := norm_sub_le_signed_sub_of_upper hwU hvU e f
      have hWVPos : 0 < ‖w - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hNe)
      have hFRew : ‖F p‖ = (‖(deriv (finiteDysonPhase t a x) w)⁻¹‖ * ‖(deriv (finiteDysonPhase t b x) v)⁻¹‖) *
          ‖Complex.exp ((finiteDysonPhase t a x sw - ((δ * (a + b) / 2 : ℝ) : ℂ)) -
            finiteDysonPhase t b x sv) * exponentialArmLogCut δ sw sv w₀ / (sw - sv) ^ 2‖ := by
        have hSub : finiteDysonPhase t a x sw - finiteDysonPhase t b x sv - ((δ * (a + b) / 2 : ℝ) : ℂ) =
            (finiteDysonPhase t a x sw - ((δ * (a + b) / 2 : ℝ) : ℂ)) - finiteDysonPhase t b x sv := by ring
        dsimp only [F, dysonDampedSignedGraphResiduePhaseKernel, dysonDampedSignedGraphResiduePointKernel, sw, sv, w, v]
        rw [hSub]; simp only [norm_div, norm_pow, norm_mul, norm_dysonConjugateIf, norm_neg]; ring
      rw [hFRew]
      have h1 := mul_le_mul_of_nonneg_left hPt (by positivity : 0 ≤ ‖(deriv (finiteDysonPhase t a x) w)⁻¹‖ *
        ‖(deriv (finiteDysonPhase t b x) v)⁻¹‖)
      have h2 : (3 * Real.pi / (ra / 2)) / ‖sw - sv‖ ≤ (6 * Real.pi / ra) / ‖w - v‖ := by
        rw [show 3 * Real.pi / (ra / 2) = 6 * Real.pi / ra by ring]
        exact div_le_div_of_nonneg_left (by positivity) hWVPos hDistS
      exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq
        (by dsimp only [K, dysonSteepPhaseUnsquaredPair, w, v]; ring)
    have hMajor := hK.const_mul (6 * Real.pi / ra)
    have hFI : IntegrableOn F (Ioo 0 ε ×ˢ Ioo 0 ε) (volume.prod volume) :=
      hMajor.mono' hFMeas.aestronglyMeasurable hDomAE
    have hB := integral_mono_ae hFI.norm hMajor hDomAE
    rw [integral_const_mul] at hB
    have hProd := mul_le_mul_of_nonneg_left hKB (by positivity : 0 ≤ 6 * Real.pi / ra)
    have hCancel : 6 * Real.pi / ra * (6750 * ra) = 40500 * Real.pi := by field_simp [hra.ne']; ring
    refine ⟨hFI, hB.trans (hProd.trans_eq hCancel |>.trans ?_)⟩
    linarith only [Real.pi_lt_four]
  -- Piece 3b: `Ioo ε (100 * ε) ×ˢ Ioo 0 ε`
  have h3b : IntegrableOn F (Ioo ε (100 * ε) ×ˢ Ioo 0 ε) (volume.prod volume) ∧
      (∫ p in Ioo ε (100 * ε) ×ˢ Ioo 0 ε, ‖F p‖ ∂volume.prod volume) ≤ (10 ^ 13 : ℝ) * Real.log P := by
    have hdU : ‖d‖ ≤ (8 / 7 : ℝ) := by rw [hd]; norm_num
    have hIeU : ‖I * eDir‖ ≤ (8 / 7 : ℝ) := by simpa only [norm_mul, norm_I, one_mul] using heDir
    have hScale100 : κ * (10 * ra) ^ 2 / 2 = 100 * ε := by nlinarith only [hScale]
    have hDirAsc : dysonSaddleHessian x u₂ v₂ * (I * eDir) ^ 2 = (((1 : ℝ) * κ : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq]; rw [show dysonSaddleHessian x u₂ v₂ * (-1 * eDir ^ 2) =
        -(dysonSaddleHessian x u₂ v₂ * eDir ^ 2) by ring, hDir₂]; simp [κ]
    obtain ⟨ε₁, hε₁, hRay₁⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₁ hMass₁ k₁
      hBand₁Strict (Or.inr rfl) hG₁ hSrc₁ hTarget₁ hκ
      (by simpa only [neg_one_mul, Complex.ofReal_neg] using hDir₁) hdU (by positivity) h10ra₁
      (by positivity : 0 < 100 * ε) hScale100.ge W hWUpper
      (fun q => by simpa only [Complex.ofReal_neg, Complex.ofReal_one, mul_neg_one, sub_eq_add_neg] using hWPhase q)
    obtain ⟨ε₂, hε₂, hRay₂⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv₂ hMass₂ k₂
      hBand₂Strict (Or.inl rfl) hG₂ hSrc₂ hTarget₂ hκ hDirAsc hIeU hra.le
      ((by linarith only [hra] : ra ≤ 10 * ra).trans h10ra₂) hε hScale.ge Z hZUpper
      (fun q => by simpa only [Complex.ofReal_one, mul_one] using hZPhase q)
    obtain ⟨sig₁, hBind₁⟩ := exists_signed_interval_quadratic_ray hκ (by positivity : 0 < 10 * ra) W s₁ G₁ d hε₁
      (hScale100 ▸ hRay₁)
    obtain ⟨sig₂, hBind₂⟩ := exists_signed_interval_quadratic_ray hκ hra Z s₂ G₂ (I * eDir) hε₂
      (hScale ▸ hRay₂)
    let S := signedAnnulus ra (10 * ra) sig₁ ×ˢ morseSignedOpenInterval ra sig₂
    let M₀ : ℝ := 210000 * C / ra ^ 2
    have hC11 : 11 ≤ C := (dysonNearFarLogConstant_bounds hP2).1
    have hC0 : 0 ≤ C := by linarith only [hC11]
    have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
    have hSubAnn : signedAnnulus ra (10 * ra) sig₁ ⊆ morseSignedOpenInterval (10 * ra) sig₁ := by
      intro p hp; cases sig₁
      · simp only [signedAnnulus, morseSignedOpenInterval, Bool.false_eq_true, if_false, mem_Ioo] at hp ⊢
        exact ⟨hp.1, hp.2.trans (by linarith only [hra])⟩
      · simp only [signedAnnulus, morseSignedOpenInterval, if_true, mem_Ioo] at hp ⊢
        exact ⟨hra.trans hp.1, hp.2⟩
    have hVolS : (volume.prod volume) S = ENNReal.ofReal (9 * ra ^ 2) := by
      dsimp only [S]; rw [Measure.prod_prod]
      have h1 : volume (signedAnnulus ra (10 * ra) sig₁) = ENNReal.ofReal (9 * ra) := by
        cases sig₁ <;> simp only [signedAnnulus, Bool.false_eq_true, if_false, if_true, Real.volume_Ioo] <;>
          congr 1 <;> ring
      have h2 : volume (morseSignedOpenInterval ra sig₂) = ENNReal.ofReal ra := by
        cases sig₂ <;> simp only [morseSignedOpenInterval, Bool.false_eq_true, if_false, if_true, Real.volume_Ioo] <;>
          congr 1 <;> ring
      rw [h1, h2, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hJI : IntegrableOn (fun _ : ℝ × ℝ => (M₀ : ℂ)) S (volume.prod volume) :=
      integrableOn_const (by rw [hVolS]; exact ENNReal.ofReal_ne_top)
    have hJB : (∫ _ in S, ‖(M₀ : ℂ)‖ ∂volume.prod volume) ≤ (10 ^ 13 : ℝ) * Real.log P := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hVolS, ENNReal.toReal_ofReal (by positivity),
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM₀]
      have hCancel : 9 * ra ^ 2 * M₀ = 1890000 * C := by dsimp only [M₀]; field_simp [hra.ne']; ring
      rw [hCancel]
      have hCup : C ≤ 10000 * Real.log P := (dysonNearFarLogConstant_bounds hP2).2
      linarith only [hCup, hLog]
    have hJacMeas : Measurable (fun p : ℝ × ℝ => |(κ * p.1) * (κ * p.2)| •
        F (twoParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ) p)) := by
      have hMap : Measurable (twoParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ)) := by
        unfold twoParameterMap dysonRadialPhaseParameter; fun_prop
      exact ((measurable_const.mul measurable_fst).mul (measurable_const.mul measurable_snd)).abs.smul
        (hFMeas.comp hMap)
    have hPt (p : ℝ × ℝ) (hp : p ∈ S) :
        ‖|(κ * p.1) * (κ * p.2)| • F (twoParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ) p)‖ ≤
          ‖(M₀ : ℂ)‖ := by
      have hp1M : p.1 ∈ morseSignedOpenInterval (10 * ra) sig₁ := hSubAnn hp.1
      have hp1Lo : ra ≤ |p.1| := by
        have h1 := hp.1; cases sig₁
        · simp only [signedAnnulus, Bool.false_eq_true, if_false, mem_Ioo] at h1
          rw [abs_of_neg (by linarith only [h1.2, hra])]; linarith only [h1.2]
        · simp only [signedAnnulus, if_true, mem_Ioo] at h1
          rw [abs_of_pos (hra.trans h1.1)]; exact h1.1.le
      have hp1Hi : |p.1| ≤ 10 * ra := abs_le.mpr (morseSignedOpenInterval_subset_Icc (by positivity) sig₁ hp1M)
      have hp2Hi : |p.2| ≤ ra := abs_le.mpr (morseSignedOpenInterval_subset_Icc hra.le sig₂ hp.2)
      have hp1Ne : p.1 ≠ 0 := by intro h; rw [h, abs_zero] at hp1Lo; linarith only [hp1Lo, hra]
      have hp2Ne : p.2 ≠ 0 := by
        have h2 := hp.2; cases sig₂
        · exact (show p.2 < 0 from h2.2).ne
        · exact (show 0 < p.2 from h2.1).ne'
      have hq1Pos : 0 < κ * p.1 ^ 2 / 2 := by positivity
      have hq2Pos : 0 < κ * p.2 ^ 2 / 2 := by positivity
      have hq1Le : κ * p.1 ^ 2 / 2 ≤ 100 * ε := by
        have hSq : p.1 ^ 2 ≤ (10 * ra) ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg p.1) hp1Hi 2
        rw [← hScale100]; nlinarith only [hSq, hκ]
      have hq2Le : κ * p.2 ^ 2 / 2 ≤ ε := by
        have hSq : p.2 ^ 2 ≤ ra ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg p.2) hp2Hi 2
        rw [← hScale]; nlinarith only [hSq, hκ]
      have hWBind : positiveCurveExtension W s₁ (κ * p.1 ^ 2 / 2) = dysonMorseRay G₁ d p.1 := hBind₁ p.1 hp1M
      have hZBind : positiveCurveExtension Z s₂ (κ * p.2 ^ 2 / 2) = dysonMorseRay G₂ (I * eDir) p.2 := hBind₂ p.2 hp.2
      let w := dysonMorseRay G₁ d p.1; let v := dysonMorseRay G₂ (I * eDir) p.2
      have hWAct : finiteDysonPhase t a x w = finiteDysonPhase t a x s₁ - ((κ * p.1 ^ 2 / 2 : ℝ) : ℂ) := by
        dsimp only [w]; rw [← hWBind, positiveCurveExtension_of_pos W s₁ hq1Pos]; exact hWPhase ⟨κ * p.1 ^ 2 / 2, hq1Pos⟩
      have hZAct : finiteDysonPhase t b x v = finiteDysonPhase t b x s₂ + ((κ * p.2 ^ 2 / 2 : ℝ) : ℂ) := by
        dsimp only [v]; rw [← hZBind, positiveCurveExtension_of_pos Z s₂ hq2Pos]; exact hZPhase ⟨κ * p.2 ^ 2 / 2, hq2Pos⟩
      have hwU : 0 < w.im := by dsimp only [w]; rw [← hWBind, positiveCurveExtension_of_pos W s₁ hq1Pos]; exact hWUpper _
      have hvU : 0 < v.im := by dsimp only [v]; rw [← hZBind, positiveCurveExtension_of_pos Z s₂ hq2Pos]; exact hZUpper _
      have hV1 := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁
        hdU h10ra₁ hp1Hi hκ (Or.inr rfl) (by simpa only [neg_one_mul, Complex.ofReal_neg] using hDir₁) hp1Ne
      have hV2 := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
        hIeU h10ra₂ (hp2Hi.trans (by linarith only [hra])) hκ (Or.inl rfl) hDirAsc hp2Ne
      obtain ⟨v1, hv1', hv1B⟩ := dysonMorseRay_derivative_bound x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hdU h10ra₁ hp1Hi
      obtain ⟨v2, hv2', hv2B⟩ := dysonMorseRay_derivative_bound x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIeU h10ra₂
        (hp2Hi.trans (by linarith only [hra]))
      have hVel : ‖deriv (dysonMorseRay G₁ d) p.1‖ * ‖deriv (dysonMorseRay G₂ (I * eDir)) p.2‖ ≤ 9 := by
        rw [hv1'.deriv, hv2'.deriv]; nlinarith only [hv1B, hv2B, norm_nonneg v1, norm_nonneg v2]
      have hSep := dyson_morse_two_chart_annulus_core_separation x ht hv₁ hv₂ hMass₁ hMass₂ G₁ G₂ hG₁ hG₂
        hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNearD heDir hra h10ra₁ h10ra₂ hCentRa hp1Lo hp1Hi hp2Hi
      have hSepS : ra / 3 ≤ ‖dysonConjugateIf e w - dysonConjugateIf f v‖ :=
        hSep.trans (norm_sub_le_signed_sub_of_upper hwU hvU e f)
      have hHW := dyson_band_global_steep_branch_height_lower_bound_of_phase x ht hv₁ hMass₁ k₁ hBand₁Strict
        (Or.inr rfl) W hWUpper (fun q => by rw [hWPhase]; push_cast; ring) ⟨κ * p.1 ^ 2 / 2, hq1Pos⟩
      have hHalfW : Real.sqrt t / 8 * Real.exp (-4 * (κ * p.1 ^ 2 / 2)) ≤ w.im := by
        dsimp only [w]; rw [← hWBind, positiveCurveExtension_of_pos W s₁ hq1Pos]
        have h := mul_nonneg (Real.sqrt_nonneg t) (Real.exp_nonneg (-4 * (κ * p.1 ^ 2 / 2))); nlinarith only [hHW, h]
      have hData := dyson_hundred_endpoint_damped_cut_data x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl k₁ k₂
        hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hOrder hw₀ hw₀Im hw₀ReU hw₀Phase
        hq1Pos hHalfW hWAct hq2Pos hq2Le hvU hZAct
      have hCut := normalized_cut_half_decay_factorized (by linarith only [hC11] : 11 ≤ 2 * C)
        hq1Pos.le hq2Pos.le (hData.conjugateIf e f)
      have hExp2' : Real.exp 2 ≤ 8 := by
        have h1 : Real.exp 1 ≤ 2.8 := Real.exp_one_lt_d9.le.trans (by norm_num)
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith only [h1, Real.exp_nonneg 1]
      have hE1 : Real.exp (-(κ * p.1 ^ 2 / 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hq1Pos])
      have hE2 : Real.exp (-(κ * p.2 ^ 2 / 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hq2Pos])
      have hQ1 : 1 + κ * p.1 ^ 2 / 2 ≤ 2 := by linarith only [hq1Le, h100ε]
      have hQ2 : 1 + κ * p.2 ^ 2 / 2 ≤ 2 := by linarith only [hq2Le, h100ε, hε]
      have hCut2400 : ‖Complex.exp (finiteDysonPhase t a x (dysonConjugateIf e w) -
          finiteDysonPhase t b x (dysonConjugateIf f v) - ((δ * (a + b) / 2 : ℝ) : ℂ)) *
          exponentialArmLogCut δ (dysonConjugateIf e w) (dysonConjugateIf f v) w₀‖ ≤ 2400 * C := by
        have hRe : (finiteDysonPhase t a x (dysonConjugateIf e w) -
            finiteDysonPhase t b x (dysonConjugateIf f v) - ((δ * (a + b) / 2 : ℝ) : ℂ)).re =
            -(κ * p.1 ^ 2 / 2) - κ * p.2 ^ 2 / 2 + C₀ := by
          simp only [Complex.sub_re, Complex.ofReal_re]
          rw [re_finiteDysonPhase_dysonConjugateIf_of_upper x t a hwU e,
            re_finiteDysonPhase_dysonConjugateIf_of_upper x t b hvU f, hWAct, hZAct]
          simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, C₀]; ring
        rw [norm_mul, Complex.norm_exp, hRe, Real.exp_add]
        have hP1 : Real.exp (-(κ * p.1 ^ 2 / 2) / 2) * (1 + κ * p.1 ^ 2 / 2) ≤ 2 := by
          have h := mul_le_mul hE1 hQ1 (by positivity) zero_le_one; linarith only [h]
        have hP2' : Real.exp (-(κ * p.2 ^ 2 / 2) / 2) * (1 + κ * p.2 ^ 2 / 2) ≤ 2 := by
          have h := mul_le_mul hE2 hQ2 (by positivity) zero_le_one; linarith only [h]
        have hProd4 : 36 * Real.exp 2 * (2 * C) *
            (Real.exp (-(κ * p.1 ^ 2 / 2) / 2) * (1 + κ * p.1 ^ 2 / 2)) *
            (Real.exp (-(κ * p.2 ^ 2 / 2) / 2) * (1 + κ * p.2 ^ 2 / 2)) ≤ 36 * 8 * (2 * C) * 2 * 2 := by
          have hA := mul_le_mul hP1 hP2' (by positivity) (by norm_num)
          have hB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp2' (by norm_num : (0 : ℝ) ≤ 36))
            (by positivity : 0 ≤ 2 * C)
          have hAll := mul_le_mul hB hA (by positivity) (by positivity)
          linarith only [hAll]
        have hCut' : Real.exp (-(κ * p.1 ^ 2 / 2) - κ * p.2 ^ 2 / 2) * Real.exp C₀ *
            ‖exponentialArmLogCut δ (dysonConjugateIf e w) (dysonConjugateIf f v) w₀‖ ≤
            36 * Real.exp 2 * (2 * C) *
              (Real.exp (-(κ * p.1 ^ 2 / 2) / 2) * (1 + κ * p.1 ^ 2 / 2)) *
              (Real.exp (-(κ * p.2 ^ 2 / 2) / 2) * (1 + κ * p.2 ^ 2 / 2)) := by
          convert hCut using 1; ring
        nlinarith only [hCut', hProd4, hC0]
      have hLHS : ‖|(κ * p.1) * (κ * p.2)| •
          F (twoParameterMap (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ) p)‖ =
          (‖deriv (dysonMorseRay G₁ d) p.1‖ * ‖deriv (dysonMorseRay G₂ (I * eDir)) p.2‖) *
            ‖Complex.exp (finiteDysonPhase t a x (dysonConjugateIf e w) -
              finiteDysonPhase t b x (dysonConjugateIf f v) - ((δ * (a + b) / 2 : ℝ) : ℂ)) *
              exponentialArmLogCut δ (dysonConjugateIf e w) (dysonConjugateIf f v) w₀‖ /
            ‖dysonConjugateIf e w - dysonConjugateIf f v‖ ^ 2 := by
        dsimp only [F, twoParameterMap, Prod.map, dysonDampedSignedGraphResiduePhaseKernel,
          dysonDampedSignedGraphResiduePointKernel, dysonRadialPhaseParameter]
        rw [hWBind, hZBind]
        simp only [norm_smul, Real.norm_eq_abs, abs_abs, norm_div, norm_pow, norm_mul,
          norm_dysonConjugateIf, norm_neg, hV1, hV2, abs_mul, abs_of_pos hκ]
        dsimp only [w, v]; ring
      rw [hLHS, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM₀]
      have hDen : (ra / 3) ^ 2 ≤ ‖dysonConjugateIf e w - dysonConjugateIf f v‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hSepS 2
      have hNum' := mul_le_mul hVel hCut2400 (norm_nonneg _) (by norm_num)
      have hDiv' := div_le_div₀ (by positivity) hNum' (by positivity) hDen
      have hEq' : 9 * (2400 * C) / (ra / 3) ^ 2 = 194400 * C / ra ^ 2 := by field_simp [hra.ne']; ring
      refine hDiv'.trans (hEq'.le.trans ?_)
      dsimp only [M₀]; exact div_le_div_of_nonneg_right (by linarith only [hC0]) (sq_nonneg _)
    obtain ⟨hI, hB⟩ := twoParameter_image_integrable_norm_le_of_dom
      (dysonRadialPhaseParameter κ) (dysonRadialPhaseParameter κ) (fun p => κ * p) (fun p => κ * p)
      (measurableSet_signedAnnulus ra (10 * ra) sig₁) (measurableSet_morseSignedOpenInterval ra sig₂)
      (fun p _ => hasDerivAt_dysonRadialPhaseParameter κ p) (fun p _ => hasDerivAt_dysonRadialPhaseParameter κ p)
      (injOn_dysonRadialPhaseParameter_signedAnnulus hκ hra sig₁) (injOn_dysonRadialPhaseParameter_signed hκ sig₂)
      F (fun _ => (M₀ : ℂ)) hJI hJB hJacMeas.aestronglyMeasurable hPt
    rw [image_dysonRadialPhaseParameter_signedAnnulus hκ hra (by linarith only [hra]) sig₁,
      image_dysonRadialPhaseParameter_signed hκ hra sig₂, hScale100, hScale] at hI hB
    exact ⟨hI, hB⟩
  -- Piece 3c: `Ioi (100 * ε) ×ˢ Ioo 0 ε`
  have h3c := dyson_damped_core_far_strip_cutoff x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift hOrder W Z hWUpper hZUpper hWPhase hZPhase
    hw₀ hw₀Im hw₀ReU hw₀Phase e f
  obtain ⟨hAllI, hAllB⟩ := integrableOn_Ioi_of_three_pieces hε (by linarith only [hε] : ε < 100 * ε)
    (Ioo 0 ε) measurableSet_Ioo F h3a.1 h3b.1 h3c.1 h3a.2 h3b.2 h3c.2
  refine ⟨hAllI, hAllB.trans ?_⟩
  have hL15 : Real.log P ≤ (Real.log P) ^ 5 := le_self_pow₀ hLog (by norm_num)
  have hL45 : (Real.log P) ^ 4 ≤ (Real.log P) ^ 5 := by
    have h := mul_le_mul_of_nonneg_left hLog (pow_nonneg (zero_le_one.trans hLog) 4)
    simpa only [mul_one, ← pow_succ] using h
  nlinarith only [hLog5, hL15, hL45]

private theorem dyson_damped_core_remote_full_strip_bound {m : ℕ}
    (x : Fin (m + 1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im -
      Real.pi * ((k₂ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| = (10000 * P ^ 10)⁻¹)
    (hOrder : dysonGraphEdge t x u₂ v₂ < dysonGraphEdge t x u₁ v₁)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁‖ ≤
      8 * P * |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂|)
    (W Z : C(Ioi (0 : ℝ), ℂ)) (hWUpper : ∀ q, 0 < (W q).im) (hZUpper : ∀ r, 0 < (Z r).im)
    (hWPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) - (q.val : ℂ))
    (hZPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) + (r.val : ℂ))
    (hWRe : ∀ q, |(W q).re| ≤ 200 * P ^ 5)
    {w_rem : ℂ} (hwRemImPos : 0 < w_rem.im)
    (hRemRe : w_rem.re ≤ -(200 * P ^ 5 + ((dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂) / t)⁻¹ +
      max 1 (10 * dysonResidueRadialCutoff x u₁ v₁ P) + |u₁| + 1))
    (hRemIm : 2 * ((dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂) / t) * |w_rem.im| ≤ 1)
    (e f : Bool) :
    let F := dysonDampedSignedGraphResiduePhaseKernel x t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) W Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) w_rem e f
    IntegrableOn F (Ioi (0 : ℝ) ×ˢ Ioo 0 (P ^ 2)⁻¹) (volume.prod volume) ∧
      (∫ p in Ioi (0 : ℝ) ×ˢ Ioo 0 (P ^ 2)⁻¹, ‖F p‖ ∂volume.prod volume) ≤
        (2 * 10 ^ 30 : ℝ) * (Real.log P) ^ 8 := by
  intro F
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let δ := (a - b) / t
  let s₁ := stieltjesSpectralPoint u₁ v₁
  let s₂ := stieltjesSpectralPoint u₂ v₂
  let C₀ := (finiteDysonPhase t a x s₁).re - (finiteDysonPhase t b x s₂).re - δ * (a + b) / 2
  let ra := dysonResidueRadialCutoff x u₁ v₁ P
  let κ := ‖dysonSaddleHessian x u₁ v₁‖
  let ε := (P ^ 2)⁻¹
  let Rgap := max 1 (10 * ra)
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hδ : 0 < δ := div_pos (sub_pos.mpr hOrder) ht
  have hRgapPos : 0 < Rgap := zero_lt_one.trans_le (le_max_left _ _)
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP, Real.exp_one_lt_d9])
  have hLog8 : 1 ≤ (Real.log P) ^ 8 := one_le_pow₀ hLog
  have hBand₁Strict := hBand₁.trans_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  have hBand₂Strict := hBand₂.trans_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  obtain ⟨G₁, G₂, d, eDir, hG₁, hG₂, hSrc₁, hSrc₂, hTarget₁, hTarget₂, hd, hNearD, heDir, hDir₁, hDir₂,
    hra, hκ, hScale, h10ra₁, h10ra₂, hCentRa⟩ :=
    exists_dyson_source_exponential_annulus_frame x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
      hP hInv hShift.le hCenters
  change 0 < ra at hra; change 0 < κ at hκ; change κ * ra ^ 2 / 2 = ε at hScale
  have hScale100 : κ * (10 * ra) ^ 2 / 2 = 100 * ε := by nlinarith only [hScale]
  have hwRemReU : w_rem.re ≤ u₁ := by
    have h1 := (abs_le.mp (le_refl |u₁|)).1
    have hP5 : 0 ≤ 200 * P ^ 5 := by positivity
    have hδInv : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
    linarith only [hRemRe, h1, hP5, hδInv, hRgapPos]
  have hGauge : Real.exp C₀ * Real.exp (δ * w_rem.re) ≤ 3 :=
    dyson_left_endpoint_exponential_cut_gauge_le_three x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl k₁ hBand₁
      hP hN hT hInv ha hb hShift.le hOrder hwRemReU
  have hFMeas : Measurable F := measurable_dysonDampedSignedGraphResiduePhaseKernel x t a b W Z s₁ s₂ w_rem e f
  -- Piece 4a: `Ioo 0 (100 * ε) ×ˢ Ioo 0 ε ⊆ Ioo 0 (100 * ε) ×ˢ Ioo 0 (100 * ε)`
  have h4a : IntegrableOn F (Ioo 0 (100 * ε) ×ˢ Ioo 0 ε) (volume.prod volume) ∧
      (∫ p in Ioo 0 (100 * ε) ×ˢ Ioo 0 ε, ‖F p‖ ∂volume.prod volume) ≤ 100000 := by
    let K := dysonSteepPhaseUnsquaredPair x t a b W Z s₁ s₂
    obtain ⟨hK, hKB⟩ := dyson_small_phase_unsquared_pair_integrable_integral_le x ht hv₁ hv₂
      hMass₁ hMass₂ k₁ k₂ hBand₁Strict hBand₂Strict G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂
      hd hNearD heDir hκ hDir₁ hDir₂ (by positivity : 0 < 10 * ra) h10ra₁ h10ra₂
      (hCentRa.trans (by linarith only [hra])) W Z hWUpper hZUpper hWPhase hZPhase
    rw [hScale100] at hK hKB
    have hDomAE : ∀ᵐ p ∂(volume.prod volume).restrict (Ioo 0 (100 * ε) ×ˢ Ioo 0 (100 * ε)),
        ‖F p‖ ≤ (3 * Real.pi / Rgap) * K p := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo),
        ae_ne_positiveCurveExtension_of_phase x W Z s₁ s₂ hWPhase] with p hp hNe
      have hp1 : 0 < p.1 := hp.1.1; have hp2 : 0 < p.2 := hp.2.1
      have hp1Le : p.1 ≤ 100 * ε := hp.1.2.le; have hp2Le : p.2 ≤ 100 * ε := hp.2.2.le
      let w := positiveCurveExtension W s₁ p.1; let v := positiveCurveExtension Z s₂ p.2
      have hWAct : finiteDysonPhase t a x w = finiteDysonPhase t a x s₁ - (p.1 : ℂ) := by
        dsimp only [w]; rw [positiveCurveExtension_of_pos W s₁ hp1]; exact hWPhase ⟨p.1, hp1⟩
      have hZAct : finiteDysonPhase t b x v = finiteDysonPhase t b x s₂ + (p.2 : ℂ) := by
        dsimp only [v]; rw [positiveCurveExtension_of_pos Z s₂ hp2]; exact hZPhase ⟨p.2, hp2⟩
      have hwU : 0 < w.im := by dsimp only [w]; rw [positiveCurveExtension_of_pos W s₁ hp1]; exact hWUpper _
      have hvU : 0 < v.im := by dsimp only [v]; rw [positiveCurveExtension_of_pos Z s₂ hp2]; exact hZUpper _
      have hwNorm := norm_dyson_band_phase_point_le_three_commonCap x ht hv₁ hMass₁ k₁ hBand₁ hP hN hT hInv ha
        (σ := -1) (q := p.1) (Or.inr rfl) hp1.le hp1Le hwU
        (by simpa only [neg_one_mul, Complex.ofReal_neg, sub_eq_add_neg] using hWAct)
      have hvNorm := norm_dyson_band_phase_point_le_three_commonCap x ht hv₂ hMass₂ k₂ hBand₂ hP hN hT hInv hb
        (σ := 1) (q := p.2) (Or.inl rfl) hp2.le hp2Le hvU (by simpa only [one_mul] using hZAct)
      have h3P : 3 * P ≤ 200 * P ^ 5 := by
        have hP5 : P ≤ P ^ 5 := le_self_pow₀ hP1 (by norm_num); nlinarith only [hP5, hP0]
      have hδInv : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
      have hGapW : Rgap ≤ (dysonConjugateIf e w).re - w_rem.re := by
        have h1 := (abs_le.mp ((Complex.abs_re_le_norm w).trans hwNorm)).1
        cases e <;> simp only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true, Complex.conj_re] <;>
          linarith only [h1, h3P, hδInv, abs_nonneg u₁, hRemRe]
      have hGapV : Rgap ≤ (dysonConjugateIf f v).re - w_rem.re := by
        have h1 := (abs_le.mp ((Complex.abs_re_le_norm v).trans hvNorm)).1
        cases f <;> simp only [dysonConjugateIf, Bool.false_eq_true, if_false, if_true, Complex.conj_re] <;>
          linarith only [h1, h3P, hδInv, abs_nonneg u₁, hRemRe]
      let sw := dysonConjugateIf e w; let sv := dysonConjugateIf f v
      have hShiftRe : ((finiteDysonPhase t a x sw - ((δ * (a + b) / 2 : ℝ) : ℂ)) -
          finiteDysonPhase t b x sv).re = C₀ - p.1 - p.2 := by
        simp only [Complex.sub_re, Complex.ofReal_re]
        rw [re_finiteDysonPhase_dysonConjugateIf_of_upper x t a hwU e,
          re_finiteDysonPhase_dysonConjugateIf_of_upper x t b hvU f, hWAct, hZAct]
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, C₀]; ring
      have hPt := norm_damped_phase_cut_le_unsquared_pair hp1.le hp2.le hδ hRgapPos hwRemImPos.le
        hGapW hGapV hGauge hShiftRe
      have hDistS : ‖w - v‖ ≤ ‖sw - sv‖ := norm_sub_le_signed_sub_of_upper hwU hvU e f
      have hWVPos : 0 < ‖w - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hNe)
      have hFRew : ‖F p‖ = (‖(deriv (finiteDysonPhase t a x) w)⁻¹‖ * ‖(deriv (finiteDysonPhase t b x) v)⁻¹‖) *
          ‖Complex.exp ((finiteDysonPhase t a x sw - ((δ * (a + b) / 2 : ℝ) : ℂ)) -
            finiteDysonPhase t b x sv) * exponentialArmLogCut δ sw sv w_rem / (sw - sv) ^ 2‖ := by
        have hSub : finiteDysonPhase t a x sw - finiteDysonPhase t b x sv - ((δ * (a + b) / 2 : ℝ) : ℂ) =
            (finiteDysonPhase t a x sw - ((δ * (a + b) / 2 : ℝ) : ℂ)) - finiteDysonPhase t b x sv := by ring
        dsimp only [F, dysonDampedSignedGraphResiduePhaseKernel, dysonDampedSignedGraphResiduePointKernel, sw, sv, w, v]
        rw [hSub]; simp only [norm_div, norm_pow, norm_mul, norm_dysonConjugateIf, norm_neg]; ring
      rw [hFRew]
      have h1 := mul_le_mul_of_nonneg_left hPt (by positivity : 0 ≤ ‖(deriv (finiteDysonPhase t a x) w)⁻¹‖ *
        ‖(deriv (finiteDysonPhase t b x) v)⁻¹‖)
      have h2 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 3 * Real.pi / Rgap) hWVPos hDistS
      exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq
        (by dsimp only [K, dysonSteepPhaseUnsquaredPair, w, v]; ring)
    have hMajor := hK.const_mul (3 * Real.pi / Rgap)
    have hFI : IntegrableOn F (Ioo 0 (100 * ε) ×ˢ Ioo 0 (100 * ε)) (volume.prod volume) :=
      hMajor.mono' hFMeas.aestronglyMeasurable hDomAE
    have hB := integral_mono_ae hFI.norm hMajor hDomAE
    rw [integral_const_mul] at hB
    have hSub : Ioo 0 (100 * ε) ×ˢ Ioo 0 ε ⊆ Ioo 0 (100 * ε) ×ˢ Ioo 0 (100 * ε) :=
      prod_mono subset_rfl (fun _ hr => ⟨hr.1, hr.2.trans (by linarith only [hε])⟩)
    refine ⟨hFI.mono_set hSub, (setIntegral_mono_set hFI.norm (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ hmem => hSub hmem)).trans ?_⟩
    have hProd := mul_le_mul_of_nonneg_left hKB (by positivity : 0 ≤ 3 * Real.pi / Rgap)
    have hR10 : 10 * ra ≤ Rgap := le_max_right _ _
    have hDiv : 3 * Real.pi / Rgap * (6750 * (10 * ra)) ≤ 20250 * Real.pi := by
      rw [show 3 * Real.pi / Rgap * (6750 * (10 * ra)) = 20250 * Real.pi * (10 * ra) / Rgap by ring,
        div_le_iff₀ hRgapPos]
      exact mul_le_mul_of_nonneg_left hR10 (by positivity)
    exact hB.trans (hProd.trans (hDiv.trans (by linarith only [Real.pi_lt_four])))
  -- Piece 4b: `Ioi (100 * ε) ×ˢ Ioo 0 ε`
  have h4b := dyson_damped_core_far_strip_remote x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift hOrder W Z hWUpper hZUpper hWPhase hZPhase hWRe
    (by linarith only [hRemRe, hRgapPos, abs_nonneg u₁]) hRemIm e f
  obtain ⟨hAllI, hAllB⟩ := integrableOn_Ioi_of_two_pieces (by positivity : 0 < 100 * ε)
    (Ioo 0 ε) measurableSet_Ioo F h4a.1 h4b.1 h4a.2 h4b.2
  exact ⟨hAllI, hAllB.trans (by nlinarith only [hLog8])⟩

/-! ## Section 4: Exported Type-II core-far principal bounds -/

/-- Uniform `(Real.log P)^8` bound for the left-far undamped Type-II principal integral
on the full core `V₀ = Sa[-ra, ra]` against `U = Sb[-T, -10 * rb]`. -/
theorem eventually_dyson_core_far_typeII_undamped_bound {m : ℕ}
    {x : Fin (m + 1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹}
    (DA : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im -
      Real.pi * ((k₂ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| ≤ (10000 * P ^ 10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁‖ ≤
      8 * P * |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂|)
    (Sa : ℝ → ℂ) (hDiffA : Differentiable ℝ Sa) (hDerivA : Continuous (deriv Sa))
    (hUpperA : ∀ s, 0 < (Sa s).im)
    (hPhaseA : ∀ s, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Sa s) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        ((‖dysonSaddleHessian x u₁ v₁‖ * s ^ 2 / 2 : ℝ) : ℂ))
    (Sb : ℝ → ℂ) (hDiffB : Differentiable ℝ Sb) (hDerivB : Continuous (deriv Sb))
    (hZeroB : Sb 0 = stieltjesSpectralPoint u₂ v₂) (hUpperB : ∀ s, 0 < (Sb s).im)
    (hPhaseB : ∀ s, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Sb s) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) +
        ((‖dysonSaddleHessian x u₂ v₂‖ * s ^ 2 / 2 : ℝ) : ℂ))
    (hOwnB : ∀ s, (DB.graph.path (Sb s).im).re < (Sb s).re ↔ 0 < s)
    (hLeftB : Tendsto (fun s => (Sb s).re) atBot atBot) :
    let a := dysonGraphEdge t x u₁ v₁
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let V₀ := c1DysonContourArc Sa hDiffA hDerivA (-ra) ra
    ∀ᶠ T : ℝ in atTop,
      let U := c1DysonContourArc Sb hDiffB hDerivB (-T) (-(10 * rb))
      ‖V₀.integral (nativePrincipalRationalGraphArm x t a DA.graph U) -
        V₀.conjugate.integral (nativePrincipalRationalGraphArm x t a DA.graph U)‖ ≤
          (10 ^ 32 : ℝ) * (Real.log P) ^ 8 := by
  intro a ra rb V₀
  let b := dysonGraphEdge t x u₂ v₂
  let s₁ := stieltjesSpectralPoint u₁ v₁
  let κ₁ := ‖dysonSaddleHessian x u₁ v₁‖
  let ε := (P ^ 2)⁻¹
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hκ₁ : 0 < κ₁ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  obtain ⟨hra, hScaleA⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  change 0 < ra at hra; change κ₁ * ra ^ 2 / 2 = ε at hScaleA
  let z₀ := Sb (-(10 * rb))
  obtain ⟨_, hz₀Re, _, hz₀Im, hz₀Phase⟩ := dyson_ten_left_endpoint_geometry x ht hv₂ hMass₂ k₂ hBand₂ hP
    DB.graph DB.at_saddle DB.phase Sb hDiffB.continuous hZeroB hUpperB hPhaseB hOwnB
  change z₀.re ≤ u₂ - (5 / 2 : ℝ) * rb at hz₀Re
  change Real.sqrt t / 8 ≤ z₀.im at hz₀Im
  change finiteDysonPhase t b x z₀ = finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂) +
    (((100 * (P ^ 2)⁻¹ : ℝ) : ℂ)) at hz₀Phase
  have hRealA (y : ℝ) (hy : 0 < y) :
      (finiteDysonPhase t a x (DA.graph.path y)).re ≤ (dysonCriticalPhase x ht a).re := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]; exact (DA.phase y hy).2
  have hImagA (y : ℝ) (hy : 0 < y) :
      (finiteDysonPhase t a x (DA.graph.path y)).im = (dysonCriticalPhase x ht a).im := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]; exact (DA.phase y hy).1
  have hAvoidZ₀ : (DA.graph.path z₀.im).re ≠ z₀.re := by
    have hCrit : finiteDysonPhase t b x z₀ = dysonCriticalPhase x ht b + ((100 * ε : ℝ) : ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]; exact hz₀Phase
    exact dyson_far_ascent_avoids_descent_graph x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl hP1 hN hT hInv
      hA hAP hX ha hb hShift DA.graph hRealA hImagA (by linarith only [hε]) (hUpperB _) hCrit
  have hAvoidSa (S : ℝ → ℂ) (hUpS : ∀ p, 0 < (S p).im)
      (hPhS : ∀ p, finiteDysonPhase t a x (S p) = finiteDysonPhase t a x s₁ + ((κ₁ * p ^ 2 / 2 : ℝ) : ℂ))
      (f : Bool) {p : ℝ} (hp : p ≠ 0) :
      (DA.graph.path (dysonConjugateIf f (S p)).im).re ≠ (dysonConjugateIf f (S p)).re := by
    intro he
    have hEq : DA.graph.path (S p).im = S p := by
      apply Complex.ext
      · cases f
        · exact he
        · simp only [dysonConjugateIf, if_true, Complex.conj_im, DA.reflection, Complex.conj_re] at he; exact he
      · rw [DA.graph.im_path]
    have h1 := (DA.phase (S p).im (hUpS p)).2
    rw [hEq, hPhS p] at h1
    simp only [Complex.add_re, Complex.ofReal_re] at h1
    have hPos : 0 < κ₁ * p ^ 2 / 2 := by positivity
    linarith only [h1, hPos]
  -- Helper: bound `V₀.integral (dysonUndampedPrincipalCutoffTransform ... z)` for any `z` with strip bound `≤ 2 * 10^30 * (log P)^8`
  have hTransferOf (z : ℂ) (hAz : (DA.graph.path z.im).re ≠ z.re)
      (hStrip : ∀ (S : ℝ → ℂ) (hDS : Differentiable ℝ S) (hUpS : ∀ p, 0 < (S p).im)
        (hPhS : ∀ p, finiteDysonPhase t a x (S p) = finiteDysonPhase t a x s₁ + ((κ₁ * p ^ 2 / 2 : ℝ) : ℂ))
        (low e f : Bool),
        let Z := dysonRadialPhaseBranch S hDS.continuous κ₁
        let F := dysonUndampedSignedGraphResiduePhaseKernel x t a (DA.sheet low) Z s₁ z e f
        IntegrableOn F (Ioi (0 : ℝ) ×ˢ Ioo 0 ε) (volume.prod volume) ∧
        (∫ p in Ioi (0 : ℝ) ×ˢ Ioo 0 ε, ‖F p‖ ∂volume.prod volume) ≤ (2 * 10 ^ 30 : ℝ) * (Real.log P) ^ 8)
      (f : Bool) :
      IntervalIntegrable (fun p => (if f then V₀.conjugate else V₀).velocity p *
        dysonUndampedPrincipalCutoffTransform x t a DA.graph z ((if f then V₀.conjugate else V₀).path p))
        volume (-ra) ra ∧
      ‖(if f then V₀.conjugate else V₀).integral (dysonUndampedPrincipalCutoffTransform x t a DA.graph z)‖ ≤
        (16 * 10 ^ 30 : ℝ) * (Real.log P) ^ 8 := by
    have hHalf (S : ℝ → ℂ) (hDS : Differentiable ℝ S) (hUpS : ∀ p, 0 < (S p).im)
        (hPhS : ∀ p, finiteDysonPhase t a x (S p) = finiteDysonPhase t a x s₁ + ((κ₁ * p ^ 2 / 2 : ℝ) : ℂ)) :
        IntegrableOn (fun p => dysonConjugateIf f (deriv S p) *
          dysonUndampedPrincipalCutoffTransform x t a DA.graph z (dysonConjugateIf f (S p))) (Ioo 0 ra) volume ∧
        (∫ p in Ioo 0 ra, ‖dysonConjugateIf f (deriv S p) *
          dysonUndampedPrincipalCutoffTransform x t a DA.graph z (dysonConjugateIf f (S p))‖) ≤
            (8 * 10 ^ 30 : ℝ) * (Real.log P) ^ 8 := by
      let Z := dysonRadialPhaseBranch S hDS.continuous κ₁
      have hZ := dysonRadialPhaseBranch_properties x hv₁ S hDS.continuous hUpS hPhS
      let K := fun low e => dysonUndampedSignedGraphResiduePhaseKernel x t a (DA.sheet low) Z s₁ z e f
      have hFull (low e : Bool) := hStrip S hDS hUpS hPhS low e f
      have hFour := fourPhaseSlice_set_integrable_integral_norm_le
        (K false false) (K true false) (K false true) (K true true)
        (hFull false false).1 (hFull true false).1 (hFull false true).1 (hFull true true).1
        (hFull false false).2 (hFull true false).2 (hFull false true).2 (hFull true true).2
      let H_slice := fun r : ℝ => -(∫ q in Ioi (0 : ℝ), K false false (q, r)) +
        (∫ q in Ioi (0 : ℝ), K true false (q, r)) + (∫ q in Ioi (0 : ℝ), K false true (q, r)) -
        (∫ q in Ioi (0 : ℝ), K true true (q, r))
      have hHMeas : StronglyMeasurable H_slice := by
        have hEach (low e : Bool) : StronglyMeasurable (fun r : ℝ => ∫ q in Ioi (0 : ℝ), K low e (q, r)) := by
          have hUnc : StronglyMeasurable (Function.uncurry fun q r => K low e (q, r)) :=
            (measurable_dysonUndampedSignedGraphResiduePhaseKernel x t a (DA.sheet low) Z s₁ z e f).stronglyMeasurable
          exact hUnc.integral_prod_left
        exact (((hEach false false).neg.add (hEach true false)).add (hEach false true)).sub (hEach true true)
      have hAE : ∀ᵐ p ∂(volume : Measure ℝ).restrict (Ioo 0 ra),
          dysonConjugateIf f (deriv S p) *
            dysonUndampedPrincipalCutoffTransform x t a DA.graph z (dysonConjugateIf f (S p)) =
          ((κ₁ * p : ℝ) : ℂ) * H_slice (dysonRadialPhaseParameter κ₁ p) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
        have hp0 : 0 < p := hp.1
        have hq0 : 0 < dysonRadialPhaseParameter κ₁ p := dysonRadialPhaseParameter_pos hκ₁ hp0.ne'
        have hAt : positiveCurveExtension Z s₁ (dysonRadialPhaseParameter κ₁ p) = S p := by
          rw [positiveCurveExtension_of_pos Z s₁ hq0]
          exact dysonRadialPhaseBranch_at_quadratic S hDS.continuous hκ₁ hp0
        have hD := deriv_dyson_positive_radial_ascent_eq_phase_velocity x ht hv₁ hMass₁ S hDS hUpS hPhS hp0
        have hId := DA.undamped_principal_cutoff_slice_identity Z z f (dysonRadialPhaseParameter κ₁ p)
          hAz hq0 hZ.1 (by rw [hAt]; exact hAvoidSa S hUpS hPhS f hp0.ne')
        change dysonConjugateIf f ((deriv (finiteDysonPhase t a x) (positiveCurveExtension Z s₁ (dysonRadialPhaseParameter κ₁ p)))⁻¹) *
            dysonUndampedPrincipalCutoffTransform x t a DA.graph z
              (dysonConjugateIf f (positiveCurveExtension Z s₁ (dysonRadialPhaseParameter κ₁ p))) =
            H_slice (dysonRadialPhaseParameter κ₁ p) at hId
        rw [hAt] at hId
        rw [hD, dysonConjugateIf_real_mul, mul_assoc, hId]
      exact dyson_positive_core_arm_transfer_of_slice x ht hv₁ hMass₁ S hDS hUpS hPhS hra hScaleA f
        (dysonUndampedPrincipalCutoffTransform x t a DA.graph z) H_slice hHMeas hFour.1
        (hFour.2.trans_eq (by ring)) hAE
    have hPos := hHalf Sa hDiffA hUpperA hPhaseA
    have hNeg := hHalf (fun p => Sa (-p)) (hDiffA.comp differentiable_neg) (fun p => hUpperA (-p))
      (fun p => by simpa only [neg_sq] using hPhaseA (-p))
    obtain ⟨hII, hB⟩ := dyson_full_core_integral_bound_of_halves hra Sa hDiffA hDerivA f _ hPos hNeg
    exact ⟨hII, hB.trans_eq (by ring)⟩
  -- Cutoff term `z₀ = Sb (-10 * rb)`
  have hCut (f : Bool) := hTransferOf z₀ hAvoidZ₀ (fun S hDS hUpS hPhS low e f' => by
    let Z := dysonRadialPhaseBranch S hDS.continuous κ₁
    have hZ := dysonRadialPhaseBranch_properties x hv₁ S hDS.continuous hUpS hPhS
    exact dyson_undamped_core_cutoff_full_strip_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
      hP hN hT hInv hA hAP hX ha hb hShift hCenters (DA.sheet low) Z (DA.sheet_upper low) hZ.1
      (DA.sheet_phase low) hZ.2 (hUpperB _) hz₀Im hz₀Re hz₀Phase e f') f
  -- Remote term `z_rem = Sb (-T)`
  obtain ⟨Zrem, qrem, hZremU, hZremP, hQTop, hZremEq⟩ :=
    dyson_radial_remote_endpoint_ascent_reparametrization x hv₂ Sb hDiffB.continuous hUpperB hPhaseB true
  have hImZero : Tendsto (fun T => (Sb (-T)).im) atTop (𝓝 0) := by
    have h1 := (tendsto_shifted_dyson_ascent_height_zero x ht b _ Zrem hZremU hZremP).comp hQTop
    exact h1.congr' (hZremEq.mono fun T hT => by simp only [Function.comp_apply, if_true] at hT ⊢; rw [hT])
  have hReBot : Tendsto (fun T => (Sb (-T)).re) atTop atBot := hLeftB.comp tendsto_neg_atTop_atBot
  let B_re : ℝ := max DA.realBound (200 * P ^ 5)
  have hSheetRe (low : Bool) (q : Ioi (0 : ℝ)) : |(DA.sheet low q).re| ≤ B_re :=
    (DA.sheet_real_source_bound k₁ hBand₁ hP1 hN hT hInv hA hAP hX ha low q).trans (le_max_right _ _)
  filter_upwards [hReBot.eventually (eventually_le_atBot (-(max B_re (3 * P) + max 1 (10 * ra) + 1))),
    (Metric.tendsto_nhds.mp hImZero) (1 / 4) (by norm_num)] with T hRemRe hRemImLt
  intro U
  have hRemIm : |(Sb (-T)).im| ≤ 1 / 4 := by
    rw [Real.dist_eq, sub_zero] at hRemImLt; exact hRemImLt.le
  have hAvoidRem : (DA.graph.path (Sb (-T)).im).re ≠ (Sb (-T)).re := by
    have h1 := (abs_le.mp ((DA.bounded_re (Sb (-T)).im).trans (le_max_left DA.realBound (200 * P ^ 5)))).1
    have h2 : B_re ≤ max B_re (3 * P) := le_max_left _ _
    have h3 : (1 : ℝ) ≤ max 1 (10 * ra) := le_max_left _ _
    linarith only [h1, h2, h3, hRemRe]
  have hRem (f : Bool) := hTransferOf (Sb (-T)) hAvoidRem (fun S hDS hUpS hPhS low e f' => by
    let Z := dysonRadialPhaseBranch S hDS.continuous κ₁
    have hZ := dysonRadialPhaseBranch_properties x hv₁ S hDS.continuous hUpS hPhS
    exact dyson_undamped_core_remote_full_strip_bound x ht hv₁ hMass₁ k₁ hBand₁ hP hN hT hInv hA hAP hX ha
      (DA.sheet low) Z (DA.sheet_upper low) hZ.1 (DA.sheet_phase low) hZ.2 (hSheetRe low) hRemRe hRemIm e f') f
  have hBranch (f : Bool) :
      ‖(if f then V₀.conjugate else V₀).integral (nativePrincipalRationalGraphArm x t a DA.graph U)‖ ≤
        (32 * 10 ^ 30 : ℝ) * (Real.log P) ^ 8 := by
    have hAE : ∀ᵐ p ∂(volume : Measure ℝ).restrict (Ioc (-ra) ra),
        (if f then V₀.conjugate else V₀).velocity p *
          nativePrincipalRationalGraphArm x t a DA.graph U ((if f then V₀.conjugate else V₀).path p) =
        (if f then V₀.conjugate else V₀).velocity p *
          dysonUndampedPrincipalCutoffTransform x t a DA.graph z₀ ((if f then V₀.conjugate else V₀).path p) -
        (if f then V₀.conjugate else V₀).velocity p *
          dysonUndampedPrincipalCutoffTransform x t a DA.graph (Sb (-T)) ((if f then V₀.conjugate else V₀).path p) := by
      have hNe0 : ∀ᵐ p : ℝ ∂(volume : Measure ℝ).restrict (Ioc (-ra) ra), p ≠ 0 :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [hNe0] with p hp
      have hPath : (if f then V₀.conjugate else V₀).path p = dysonConjugateIf f (Sa p) := by cases f <;> rfl
      rw [hPath, nativePrincipalRationalGraphArm_eq_cutoff_sub DA U _ (hAvoidSa Sa hUpperA hPhaseA f hp) hAvoidRem hAvoidZ₀]
      change _ = _ * dysonUndampedPrincipalCutoffTransform x t a DA.graph (U.path (-(10 * rb))) _ -
        _ * dysonUndampedPrincipalCutoffTransform x t a DA.graph (U.path (-T)) _
      ring
    have hEqInt : (if f then V₀.conjugate else V₀).integral (nativePrincipalRationalGraphArm x t a DA.graph U) =
        (if f then V₀.conjugate else V₀).integral (dysonUndampedPrincipalCutoffTransform x t a DA.graph z₀) -
        (if f then V₀.conjugate else V₀).integral (dysonUndampedPrincipalCutoffTransform x t a DA.graph (Sb (-T))) := by
      unfold DysonContourArc.integral
      rw [intervalIntegral.integral_of_le (by linarith only [hra]),
        intervalIntegral.integral_of_le (by linarith only [hra]),
        intervalIntegral.integral_of_le (by linarith only [hra]),
        integral_congr_ae hAE,
        integral_sub ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith only [hra])).mp (hCut f).1)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith only [hra])).mp (hRem f).1)]
    rw [hEqInt]
    exact (norm_sub_le _ _).trans (by linarith only [(hCut f).2, (hRem f).2])
  have hB0 := hBranch false; have hB1 := hBranch true
  simp only [Bool.false_eq_true, if_false, if_true] at hB0 hB1
  have hLog0 : 0 ≤ (Real.log P) ^ 8 := pow_nonneg (Real.log_nonneg hP1) 8
  exact (norm_sub_le _ _).trans (by nlinarith only [hB0, hB1, hLog0])

/-- Uniform `(Real.log P)^8` bound for the left-far damped Type-II principal integral
on the full core `U₀ = Sb[-rb, rb]` against `V = Sa[-T, -10 * ra]`. -/
theorem eventually_dyson_core_far_typeII_damped_bound {m : ℕ}
    {x : Fin (m + 1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹}
    (DA : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im -
      Real.pi * ((k₁ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im -
      Real.pi * ((k₂ : ℝ) + 1 / 2)| ≤ 1 / 4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂| = (10000 * P ^ 10)⁻¹)
    (hOrder : dysonGraphEdge t x u₂ v₂ < dysonGraphEdge t x u₁ v₁)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂ - stieltjesSpectralPoint u₁ v₁‖ ≤
      8 * P * |dysonGraphEdge t x u₁ v₁ - dysonGraphEdge t x u₂ v₂|)
    (Sa : ℝ → ℂ) (hDiffA : Differentiable ℝ Sa) (hDerivA : Continuous (deriv Sa))
    (hZeroA : Sa 0 = stieltjesSpectralPoint u₁ v₁) (hUpperA : ∀ s, 0 < (Sa s).im)
    (hPhaseA : ∀ s, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Sa s) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁) +
        ((‖dysonSaddleHessian x u₁ v₁‖ * s ^ 2 / 2 : ℝ) : ℂ))
    (hOwnA : ∀ s, (DA.graph.path (Sa s).im).re < (Sa s).re ↔ 0 < s)
    (hLeftA : Tendsto (fun s => (Sa s).re) atBot atBot)
    (Sb : ℝ → ℂ) (hDiffB : Differentiable ℝ Sb) (hDerivB : Continuous (deriv Sb))
    (hUpperB : ∀ s, 0 < (Sb s).im)
    (hPhaseB : ∀ s, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Sb s) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂) +
        ((‖dysonSaddleHessian x u₂ v₂‖ * s ^ 2 / 2 : ℝ) : ℂ)) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let U₀ := c1DysonContourArc Sb hDiffB hDerivB (-rb) rb
    ∀ᶠ T : ℝ in atTop,
      let V := c1DysonContourArc Sa hDiffA hDerivA (-T) (-(10 * ra))
      ‖U₀.integral (nativePrincipalExponentialGraphArm x t a b DA.graph V) -
        U₀.conjugate.integral (nativePrincipalExponentialGraphArm x t a b DA.graph V)‖ ≤
          (10 ^ 32 : ℝ) * (Real.log P) ^ 8 := by
  intro a b ra rb U₀
  let δ := (a - b) / t
  let s₁ := stieltjesSpectralPoint u₁ v₁
  let s₂ := stieltjesSpectralPoint u₂ v₂
  let κ₂ := ‖dysonSaddleHessian x u₂ v₂‖
  let ε := (P ^ 2)⁻¹
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hδ : 0 < δ := div_pos (sub_pos.mpr hOrder) ht
  have hκ₂ : 0 < κ₂ := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  obtain ⟨hra, _⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hrb, hScaleB⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < ra at hra; change 0 < rb at hrb; change κ₂ * rb ^ 2 / 2 = ε at hScaleB
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP, Real.exp_one_lt_d9])
  have hLog58 : (Real.log P) ^ 5 ≤ (Real.log P) ^ 8 := pow_le_pow_right₀ hLog (by norm_num)
  let w₀ := Sa (-(10 * ra))
  obtain ⟨_, hw₀Re, _, hw₀Im, hw₀Phase⟩ := dyson_ten_left_endpoint_geometry x ht hv₁ hMass₁ k₁ hBand₁ hP
    DA.graph DA.at_saddle DA.phase Sa hDiffA.continuous hZeroA hUpperA hPhaseA hOwnA
  change w₀.re ≤ u₁ - (5 / 2 : ℝ) * ra at hw₀Re
  change Real.sqrt t / 8 ≤ w₀.im at hw₀Im
  change finiteDysonPhase t a x w₀ = finiteDysonPhase t a x s₁ + (((100 * (P ^ 2)⁻¹ : ℝ) : ℂ)) at hw₀Phase
  have hAvoidW₀ : (DA.graph.path w₀.im).re ≠ w₀.re := by
    intro he
    have hEq : DA.graph.path w₀.im = w₀ := Complex.ext he (DA.graph.im_path w₀.im)
    have h1 := (DA.phase w₀.im (hUpperA _)).2
    rw [hEq, hw₀Phase] at h1
    simp only [Complex.add_re, Complex.ofReal_re] at h1
    linarith only [h1, hε]
  have hAvoidSbAE (S : ℝ → ℂ) (hDS : Differentiable ℝ S) (hUpS : ∀ p, 0 < (S p).im)
      (hPhS : ∀ p, finiteDysonPhase t b x (S p) = finiteDysonPhase t b x s₂ + ((κ₂ * p ^ 2 / 2 : ℝ) : ℂ))
      (f : Bool) :
      ∀ᵐ p : ℝ ∂volume, (DA.graph.path (dysonConjugateIf f (S p)).im).re ≠ (dysonConjugateIf f (S p)).re :=
    DA.ae_radial_other_graph_avoidance (hv₁ := hv₂) hOrder.ne' S hDS hUpS hPhS f
  -- Helper: bound `U₀.integral (dysonDampedPrincipalCutoffTransform ... z)` for any `z` with strip bound `≤ 2 * 10^30 * (log P)^8`
  have hTransferOf (z : ℂ) (hAz : (DA.graph.path z.im).re ≠ z.re)
      (hStrip : ∀ (S : ℝ → ℂ) (hDS : Differentiable ℝ S) (hUpS : ∀ p, 0 < (S p).im)
        (hPhS : ∀ p, finiteDysonPhase t b x (S p) = finiteDysonPhase t b x s₂ + ((κ₂ * p ^ 2 / 2 : ℝ) : ℂ))
        (low e f : Bool),
        let Z := dysonRadialPhaseBranch S hDS.continuous κ₂
        let F := dysonDampedSignedGraphResiduePhaseKernel x t a b (DA.sheet low) Z s₁ s₂ z e f
        IntegrableOn F (Ioi (0 : ℝ) ×ˢ Ioo 0 ε) (volume.prod volume) ∧
        (∫ p in Ioi (0 : ℝ) ×ˢ Ioo 0 ε, ‖F p‖ ∂volume.prod volume) ≤ (2 * 10 ^ 30 : ℝ) * (Real.log P) ^ 8)
      (f : Bool) :
      IntervalIntegrable (fun p => (if f then U₀.conjugate else U₀).velocity p *
        dysonDampedPrincipalCutoffTransform x t a b DA.graph z ((if f then U₀.conjugate else U₀).path p))
        volume (-rb) rb ∧
      ‖(if f then U₀.conjugate else U₀).integral (dysonDampedPrincipalCutoffTransform x t a b DA.graph z)‖ ≤
        (16 * 10 ^ 30 : ℝ) * (Real.log P) ^ 8 := by
    have hHalf (S : ℝ → ℂ) (hDS : Differentiable ℝ S) (hUpS : ∀ p, 0 < (S p).im)
        (hPhS : ∀ p, finiteDysonPhase t b x (S p) = finiteDysonPhase t b x s₂ + ((κ₂ * p ^ 2 / 2 : ℝ) : ℂ)) :
        IntegrableOn (fun p => dysonConjugateIf f (deriv S p) *
          dysonDampedPrincipalCutoffTransform x t a b DA.graph z (dysonConjugateIf f (S p))) (Ioo 0 rb) volume ∧
        (∫ p in Ioo 0 rb, ‖dysonConjugateIf f (deriv S p) *
          dysonDampedPrincipalCutoffTransform x t a b DA.graph z (dysonConjugateIf f (S p))‖) ≤
            (8 * 10 ^ 30 : ℝ) * (Real.log P) ^ 8 := by
      let Z := dysonRadialPhaseBranch S hDS.continuous κ₂
      have hZ := dysonRadialPhaseBranch_properties x hv₂ S hDS.continuous hUpS hPhS
      let K := fun low e => dysonDampedSignedGraphResiduePhaseKernel x t a b (DA.sheet low) Z s₁ s₂ z e f
      have hFull (low e : Bool) := hStrip S hDS hUpS hPhS low e f
      have hFour := fourPhaseSlice_set_integrable_integral_norm_le
        (K false false) (K true false) (K false true) (K true true)
        (hFull false false).1 (hFull true false).1 (hFull false true).1 (hFull true true).1
        (hFull false false).2 (hFull true false).2 (hFull false true).2 (hFull true true).2
      let H_slice := fun r : ℝ => -(∫ q in Ioi (0 : ℝ), K false false (q, r)) +
        (∫ q in Ioi (0 : ℝ), K true false (q, r)) + (∫ q in Ioi (0 : ℝ), K false true (q, r)) -
        (∫ q in Ioi (0 : ℝ), K true true (q, r))
      have hHMeas : StronglyMeasurable H_slice := by
        have hEach (low e : Bool) : StronglyMeasurable (fun r : ℝ => ∫ q in Ioi (0 : ℝ), K low e (q, r)) := by
          have hUnc : StronglyMeasurable (Function.uncurry fun q r => K low e (q, r)) :=
            (measurable_dysonDampedSignedGraphResiduePhaseKernel x t a b (DA.sheet low) Z s₁ s₂ z e f).stronglyMeasurable
          exact hUnc.integral_prod_left
        exact (((hEach false false).neg.add (hEach true false)).add (hEach false true)).sub (hEach true true)
      have hAE : ∀ᵐ p ∂(volume : Measure ℝ).restrict (Ioo 0 rb),
          dysonConjugateIf f (deriv S p) *
            dysonDampedPrincipalCutoffTransform x t a b DA.graph z (dysonConjugateIf f (S p)) =
          ((κ₂ * p : ℝ) : ℂ) * H_slice (dysonRadialPhaseParameter κ₂ p) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae (hAvoidSbAE S hDS hUpS hPhS f)] with p hp hAv
        have hp0 : 0 < p := hp.1
        have hq0 : 0 < dysonRadialPhaseParameter κ₂ p := dysonRadialPhaseParameter_pos hκ₂ hp0.ne'
        have hAt : positiveCurveExtension Z s₂ (dysonRadialPhaseParameter κ₂ p) = S p := by
          rw [positiveCurveExtension_of_pos Z s₂ hq0]
          exact dysonRadialPhaseBranch_at_quadratic S hDS.continuous hκ₂ hp0
        have hD := deriv_dyson_positive_radial_ascent_eq_phase_velocity x ht hv₂ hMass₂ S hDS hUpS hPhS hp0
        have hId := DA.damped_principal_cutoff_slice_identity hOrder Z s₂ z f (dysonRadialPhaseParameter κ₂ p)
          hAz hq0 hZ.1 (by rw [hAt]; exact hAv)
        change dysonConjugateIf f ((deriv (finiteDysonPhase t b x) (positiveCurveExtension Z s₂ (dysonRadialPhaseParameter κ₂ p)))⁻¹) *
            dysonDampedPrincipalCutoffTransform x t a b DA.graph z
              (dysonConjugateIf f (positiveCurveExtension Z s₂ (dysonRadialPhaseParameter κ₂ p))) =
            H_slice (dysonRadialPhaseParameter κ₂ p) at hId
        rw [hAt] at hId
        rw [hD, dysonConjugateIf_real_mul, mul_assoc, hId]
      exact dyson_positive_core_arm_transfer_of_slice x ht hv₂ hMass₂ S hDS hUpS hPhS hrb hScaleB f
        (dysonDampedPrincipalCutoffTransform x t a b DA.graph z) H_slice hHMeas hFour.1
        (hFour.2.trans_eq (by ring)) hAE
    have hPos := hHalf Sb hDiffB hUpperB hPhaseB
    have hNeg := hHalf (fun p => Sb (-p)) (hDiffB.comp differentiable_neg) (fun p => hUpperB (-p))
      (fun p => by simpa only [neg_sq] using hPhaseB (-p))
    obtain ⟨hII, hB⟩ := dyson_full_core_integral_bound_of_halves hrb Sb hDiffB hDerivB f _ hPos hNeg
    exact ⟨hII, hB.trans_eq (by ring)⟩
  -- Cutoff term `w₀ = Sa (-10 * ra)`
  have hCut (f : Bool) := hTransferOf w₀ hAvoidW₀ (fun S hDS hUpS hPhS low e f' => by
    let Z := dysonRadialPhaseBranch S hDS.continuous κ₂
    have hZ := dysonRadialPhaseBranch_properties x hv₂ S hDS.continuous hUpS hPhS
    obtain ⟨hI, hB⟩ := dyson_damped_core_cutoff_full_strip_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
      hP hN hT hInv hA hAP hX ha hb hShift hOrder hCenters (DA.sheet low) Z (DA.sheet_upper low) hZ.1
      (DA.sheet_phase low) hZ.2 (hUpperA _) hw₀Im hw₀Re hw₀Phase e f'
    exact ⟨hI, hB.trans (by nlinarith only [hLog58, pow_nonneg (zero_le_one.trans hLog) 8])⟩) f
  -- Remote term `w_rem = Sa (-T)`
  obtain ⟨Zrem, qrem, hZremU, hZremP, hQTop, hZremEq⟩ :=
    dyson_radial_remote_endpoint_ascent_reparametrization x hv₁ Sa hDiffA.continuous hUpperA hPhaseA true
  have hImZero : Tendsto (fun T => (Sa (-T)).im) atTop (𝓝 0) := by
    have h1 := (tendsto_shifted_dyson_ascent_height_zero x ht a _ Zrem hZremU hZremP).comp hQTop
    exact h1.congr' (hZremEq.mono fun T hT => by simp only [Function.comp_apply, if_true] at hT ⊢; rw [hT])
  have hReBot : Tendsto (fun T => (Sa (-T)).re) atTop atBot := hLeftA.comp tendsto_neg_atTop_atBot
  have hSheetRe (low : Bool) (q : Ioi (0 : ℝ)) : |(DA.sheet low q).re| ≤ 200 * P ^ 5 :=
    DA.sheet_real_source_bound k₁ hBand₁ hP1 hN hT hInv hA hAP hX ha low q
  filter_upwards [hReBot.eventually (eventually_le_atBot (-(max DA.realBound (200 * P ^ 5) + δ⁻¹ +
      max 1 (10 * ra) + |u₁| + 1))),
    (Metric.tendsto_nhds.mp hImZero) ((2 * δ)⁻¹) (by positivity)] with T hRemRe hRemImLt
  intro V
  have hRemIm : 2 * δ * |(Sa (-T)).im| ≤ 1 := by
    rw [Real.dist_eq, sub_zero] at hRemImLt
    have h := mul_le_mul_of_nonneg_left hRemImLt.le (by positivity : 0 ≤ 2 * δ)
    rwa [mul_inv_cancel₀ (by positivity)] at h
  have hAvoidRem : (DA.graph.path (Sa (-T)).im).re ≠ (Sa (-T)).re := by
    have h1 := (abs_le.mp ((DA.bounded_re (Sa (-T)).im).trans (le_max_left DA.realBound (200 * P ^ 5)))).1
    have h2 : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
    have h3 : (1 : ℝ) ≤ max 1 (10 * ra) := le_max_left _ _
    linarith only [h1, h2, h3, abs_nonneg u₁, hRemRe]
  have hRem (f : Bool) := hTransferOf (Sa (-T)) hAvoidRem (fun S hDS hUpS hPhS low e f' => by
    let Z := dysonRadialPhaseBranch S hDS.continuous κ₂
    have hZ := dysonRadialPhaseBranch_properties x hv₂ S hDS.continuous hUpS hPhS
    exact dyson_damped_core_remote_full_strip_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
      hP hN hT hInv hA hAP hX ha hb hShift hOrder hCenters (DA.sheet low) Z (DA.sheet_upper low) hZ.1
      (DA.sheet_phase low) hZ.2 (hSheetRe low) (hUpperA _)
      (by have hM : 200 * P ^ 5 ≤ max DA.realBound (200 * P ^ 5) := le_max_right _ _; linarith only [hRemRe, hM])
      hRemIm e f') f
  have hBranch (f : Bool) :
      ‖(if f then U₀.conjugate else U₀).integral (nativePrincipalExponentialGraphArm x t a b DA.graph V)‖ ≤
        (32 * 10 ^ 30 : ℝ) * (Real.log P) ^ 8 := by
    have hAE : ∀ᵐ p ∂(volume : Measure ℝ).restrict (Ioc (-rb) rb),
        (if f then U₀.conjugate else U₀).velocity p *
          nativePrincipalExponentialGraphArm x t a b DA.graph V ((if f then U₀.conjugate else U₀).path p) =
        (if f then U₀.conjugate else U₀).velocity p *
          dysonDampedPrincipalCutoffTransform x t a b DA.graph w₀ ((if f then U₀.conjugate else U₀).path p) -
        (if f then U₀.conjugate else U₀).velocity p *
          dysonDampedPrincipalCutoffTransform x t a b DA.graph (Sa (-T)) ((if f then U₀.conjugate else U₀).path p) := by
      filter_upwards [ae_restrict_of_ae (hAvoidSbAE Sb hDiffB hUpperB hPhaseB f)] with p hAv
      have hPath : (if f then U₀.conjugate else U₀).path p = dysonConjugateIf f (Sb p) := by cases f <;> rfl
      rw [hPath, nativePrincipalExponentialGraphArm_eq_cutoff_sub DA hOrder V _
        (fun i => dysonConjugateIf_ne_real_of_upper (hUpperB p) f (x i)) hAv hAvoidRem hAvoidW₀]
      change _ = _ * dysonDampedPrincipalCutoffTransform x t a b DA.graph (V.path (-(10 * ra))) _ -
        _ * dysonDampedPrincipalCutoffTransform x t a b DA.graph (V.path (-T)) _
      ring
    have hEqInt : (if f then U₀.conjugate else U₀).integral (nativePrincipalExponentialGraphArm x t a b DA.graph V) =
        (if f then U₀.conjugate else U₀).integral (dysonDampedPrincipalCutoffTransform x t a b DA.graph w₀) -
        (if f then U₀.conjugate else U₀).integral (dysonDampedPrincipalCutoffTransform x t a b DA.graph (Sa (-T))) := by
      unfold DysonContourArc.integral
      rw [intervalIntegral.integral_of_le (by linarith only [hrb]),
        intervalIntegral.integral_of_le (by linarith only [hrb]),
        intervalIntegral.integral_of_le (by linarith only [hrb]),
        integral_congr_ae hAE,
        integral_sub ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith only [hrb])).mp (hCut f).1)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith only [hrb])).mp (hRem f).1)]
    rw [hEqInt]
    exact (norm_sub_le _ _).trans (by linarith only [(hCut f).2, (hRem f).2])
  have hB0 := hBranch false; have hB1 := hBranch true
  simp only [Bool.false_eq_true, if_false, if_true] at hB0 hB1
  have hLog0 : 0 ≤ (Real.log P) ^ 8 := pow_nonneg (Real.log_nonneg hP1) 8
  exact (norm_sub_le _ _).trans (by nlinarith only [hB0, hB1, hLog0])

end
end AggarwalHuang
