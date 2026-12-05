module

public import HalfSpaceKPZ.Polymer.OConnellYorSheetNoiseTranslationLimit
public import HalfSpaceKPZ.Polymer.OConnellYorSinglePathDurationLimit

/-! # The exact common-noise SHE limit of moving-clock fixed pins -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped Topology NNReal

namespace HalfSpaceKPZ.Polymer

/-- The fixed reference jump count for the origin-to-origin polymer. -/
@[expose] def oyFixedPinReferenceCount (N : ℕ) (t : ℝ) : ℕ := oyDiffusiveCount N 0 0 t 0

/-- The fixed reference terminal strip for the origin-to-origin polymer. -/
@[expose] def oyFixedPinReferenceBase (N : ℕ) (t : ℝ) : ℕ := (oyDiffusiveRank N 0 t).toNat

private theorem tendsto_oyFixedPinPoissonNormalization {t : ℝ} (ht : 0 < t)
    {a : ℕ → ℝ} (ha : ∀ N,0 < a N) (hA : Tendsto a atTop (𝓝 1)) {c : ℝ}
    (hC : Tendsto (fun N : ℕ ↦ √(N:ℝ)*(a N-1)) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ ↦ √(N:ℝ)*oyPoissonAtom ((N:ℝ)*(a N*t)).toNNReal (oyFixedPinReferenceCount N t))
      atTop (𝓝 (heatKernel t.toNNReal (c*t))) := by
  let k (N : ℕ) := oyFixedPinReferenceCount N t
  let r (N : ℕ) := ((N:ℝ)*(a N*t)).toNNReal
  have hR (N : ℕ) : (r N:ℝ) = (N:ℝ)*(a N*t) :=
    Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (ha N).le ht.le))
  have hRN : Tendsto (fun N : ℕ ↦ (r N:ℝ)/N) atTop (𝓝 t) := by
    have h := hA.mul_const t
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    rw [hR]
    field_simp
  obtain ⟨_,hK,hKshift⟩ := oyDiffusiveCount_scaling (x := 0) (y := 0) ht
  simp only [sub_zero] at hK hKshift
  have hShift : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(r N:ℝ))/√(N:ℝ)) atTop (𝓝 (-(c*t))) := by
    have h := hKshift.sub (hC.mul_const t)
    rw [zero_sub] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
    have hRoot := (sqrt_pos.mpr hN').ne'
    change ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)-√(N:ℝ)*(a N-1)*t = _
    rw [hR]
    field_simp [hRoot]
    rw [sq_sqrt hN'.le]
    ring
  have h := tendsto_sqrt_mul_poissonMeasure_real_singleton_varyingRate ht hRN hK hShift
  simpa only [heatKernel_neg,←oyPoissonAtom_natCast,r,k,oyFixedPinReferenceCount] using h

/-- Moving the terminal duration on the common lattice pins gives the
unnormalized continuum kernel at the corresponding spatial displacement. -/
theorem tendsto_oyFixedPinWickTest_duration {t : ℝ} (ht : 0 < t)
    {a : ℕ → ℝ} (ha : ∀ N,0 < a N) (hA : Tendsto a atTop (𝓝 1)) {c : ℝ}
    (hC : Tendsto (fun N : ℕ ↦ √(N:ℝ)*(a N-1)) atTop (𝓝 c)) :
    Tendsto (fun N ↦ oyFixedPinWickTest N (oyFixedPinReferenceBase N t) (oyFixedPinReferenceCount N t) 0 (a N*t))
      atTop (𝓝 (fullSHEKernel 0 0 t (c*t) ht)) := by
  have h := (tendsto_oyFixedPinPoissonNormalization ht ha hA hC).smul
    (tendsto_oyRescaledWickPartitionL2_duration ht 0 0 ha hA hC)
  rw [zero_add] at h
  have hHeat : heatKernel t.toNNReal (c*t) ≠ 0 :=
    (heatKernel_pos (Real.toNNReal_pos.mpr ht).ne' _).ne'
  simpa only [oyFixedPinWickTest,oyFixedPinReferenceBase,oyFixedPinReferenceCount,oyNormalizedSHEKernel,
    fullSHEKernel,sub_zero,zero_add,smul_smul,mul_inv_cancel₀ hHeat,one_smul] using h

/-- In the actual common noise the fixed-pin clock window with arbitrary
spatial source converges to the exact full-space SHE kernel. Common pins
permit joint testing over any finite collection of source/target pairs. -/
theorem tendsto_oyFixedPinWickTest_sheet {t : ℝ} (ht : 0 < t) (x y : ℝ)
    {b : ℕ → ℕ} {s a : ℕ → ℝ} (hs₀ : ∀ᶠ N in atTop,0 ≤ s N) (hs : Tendsto s atTop (𝓝 0))
    (ha : ∀ N,0 < a N) (hA : Tendsto a atTop (𝓝 1))
    (hC : Tendsto (fun N : ℕ ↦ √(N:ℝ)*(a N-1)) atTop (𝓝 ((y-x)/t)))
    (hPin : ∀ᶠ N : ℕ in atTop, (b N:ℝ) - (oyFixedPinReferenceBase N t:ℝ)+(N:ℝ)*s N = √(N:ℝ)*x) :
    Tendsto (fun N ↦ oyFixedPinWickTest N (b N) (oyFixedPinReferenceCount N t) (s N) (s N+a N*t))
      atTop (𝓝 (fullSHEKernel 0 x t y ht)) := by
  let k (N : ℕ) := oyFixedPinReferenceCount N t
  let r (N : ℕ) := oyFixedPinReferenceBase N t
  let Z (N : ℕ) := oyFixedPinWickTest N (r N) (k N) 0 (a N*t)
  let U (N : ℕ) := oyWhiteNoiseReindexIsometry (measurePreserving_spaceTimeTranslate (-x) (-s N))
  let W := oyWhiteNoiseReindexIsometry (measurePreserving_spaceTimeTranslate (-x) 0)
  let A := fullSHEKernel 0 0 t (y-x) ht
  let B := fullSHEKernel 0 x t y ht
  have hZ : Tendsto Z atTop (𝓝 A) := by
    have h := tendsto_oyFixedPinWickTest_duration ht ha hA hC
    rwa [div_mul_cancel₀ _ ht.ne'] at h
  have hX : ∀ᶠ N in atTop, U N (Z N) =
      oyFixedPinWickTest N (b N) (k N) (s N) (s N+a N*t) := by
    filter_upwards [hs₀,hPin,eventually_gt_atTop (0:ℕ)] with N hSN hPN hN
    let he := measurePreserving_oyFixedPinNoisePoint N ((b N:ℤ)-r N) (s N)
    let hg := measurePreserving_spaceTimeTranslate (-x) (-s N)
    have hx : ((↑((b N:ℤ)-r N):ℝ)+(N:ℝ)*s N)/√(N:ℝ) = x := by
      rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,hPN]
      field_simp [ne_of_gt (sqrt_pos.mpr (Nat.cast_pos.mpr hN))]
    have hL : Function.LeftInverse (oyFixedPinNoisePoint N ((b N:ℤ)-r N) (s N))
        (fun p : ℝ × ℝ ↦ (p.1+-x,p.2+-s N)) := by
      intro p
      change (p.1+-x+((↑((b N:ℤ)-r N):ℝ)+(N:ℝ)*s N)/√(N:ℝ),p.2+-s N+s N) = p
      rw [hx]
      simp
    have hG := compMeasurePreserving_oyFixedPinWickTest_translate hN (b N) (r N) (k N) hSN (mul_pos (ha N) ht)
    have hI := oyWhiteNoiseReindexIsometry_leftInverse he hg hL
    change oyWhiteNoiseReindexIsometry he (oyFixedPinWickTest N (b N) (k N) (s N) (s N+a N*t)) = Z N at hG
    rw [←hG]
    exact hI _
  have hKernel : A = (heatKernel t.toNNReal (y-x)) • oyNormalizedSHEKernel t 0 (y-x) ht := by
    change A = heatKernel t.toNNReal (y-x) • ((heatKernel t.toNNReal ((y-x)-0))⁻¹ • A)
    rw [sub_zero,smul_smul,mul_inv_cancel₀ (heatKernel_pos (Real.toNNReal_pos.mpr ht).ne' _).ne',one_smul]
  have hW : W A = B := by
    change oyWhiteNoiseReindexIsometry (measurePreserving_spaceTimeTranslate (-x) 0) A = B
    rw [hKernel,map_smul,oyWhiteNoiseReindexIsometry_normalizedSHE_translate ht x 0 (y-x)]
    rw [zero_add,sub_add_cancel]
    change heatKernel t.toNNReal (y-x) • ((heatKernel t.toNNReal (y-x))⁻¹ • B) = B
    rw [smul_smul,mul_inv_cancel₀ (heatKernel_pos (Real.toNNReal_pos.mpr ht).ne' (y-x)).ne',one_smul]
  have hShift : Tendsto (fun N ↦ U N A) atTop (𝓝 (W A)) := by
    have hD : Tendsto (fun N ↦ (-x,-s N)) atTop (𝓝 (-x,(0:ℝ))) :=
      tendsto_const_nhds.prodMk_nhds (by simpa only [neg_zero] using hs.neg)
    have h := (tendsto_oyWhiteNoiseReindexIsometry_normalizedSHE_translate ht 0 (y-x) hD).const_smul
      (heatKernel t.toNNReal (y-x))
    simpa only [U,W,hKernel,map_smul] using h
  have hBoth : Tendsto (fun N ↦ U N (Z N)) atTop (𝓝 B) := by
    rw [←hW]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hZ (ε/2) (half_pos hε),
      Metric.tendsto_nhds.mp hShift (ε/2) (half_pos hε)] with N hZ' hS'
    refine (dist_triangle (U N (Z N)) (U N A) (W A)).trans_lt ?_
    rw [(U N).isometry.dist_eq]
    linarith
  exact hBoth.congr' hX

end HalfSpaceKPZ.Polymer
