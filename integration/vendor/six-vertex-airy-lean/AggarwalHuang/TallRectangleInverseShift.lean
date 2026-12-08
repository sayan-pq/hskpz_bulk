import AggarwalHuang.TallRectangleLimitShift

/-!
# Recovery of the uncentred inverted height

The limit of bridges between centred endpoints is the translate of
the original measure process. Translation of the generalized inverse
then changes only the constant and linear coefficients in the edge
expansion.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped Topology ENNReal

noncomputable section

theorem measureReal_tallTranslatedProcess_total (ν : UnitTime → Measure ℝ)
    (c d : ℝ) (t : UnitTime) :
    tallTranslatedProcess ν c d t univ = ν t univ := by
  have hM : Measurable (fun z : ℝ => z+unitChord c d t) := measurable_id.add_const _
  rw [tallTranslatedProcess,Measure.map_apply hM MeasurableSet.univ,preimage_univ]

private theorem exists_measureReal_Ici_gt {ν : Measure ℝ} {y : ℝ}
    (hν : ν univ ≠ ∞) (hy : y < ν.real univ) : ∃ z : ℝ, y < ν.real (Ici z) := by
  have h := (ENNReal.tendsto_toReal hν).comp (tendsto_measure_Ici_atBot ν)
  exact (h.eventually_const_lt hy).exists

theorem invertedHeight_tallTranslatedProcess
    (ν : UnitTime → Measure ℝ) (c d : ℝ) (t : UnitTime) (y : ℝ)
    (hFinite : ν t univ ≠ ∞) (hY : y ∈ Ico 0 ((ν t).real univ))
    (hBound : ∃ z, (ν t).real (Ici z) = 0) :
    invertedHeight (tallTranslatedProcess ν c d t) y =
      invertedHeight (ν t) y+unitChord c d t := by
  let h := unitChord c d t
  let e : ℝ ≃o ℝ := OrderIso.addRight h
  obtain rfl | hy := hY.1.eq_or_lt
  · let D₀ := {z : ℝ | (ν t).real (Ici z) = 0}
    let D₁ := {z : ℝ | (tallTranslatedProcess ν c d t).real (Ici z) = 0}
    have he : D₁ = e '' D₀ := by
      ext z
      change (tallTranslatedProcess ν c d t).real (Ici z) = 0 ↔
        ∃ w ∈ D₀, w+h = z
      rw [tallTranslatedProcess_tail]
      constructor
      · intro hz
        exact ⟨z-h,hz,sub_add_cancel _ _⟩
      · rintro ⟨w,hw,rfl⟩
        change (ν t).real (Ici w) = 0 at hw
        simpa only [h,add_sub_cancel_right] using hw
    obtain ⟨z,hz⟩ := exists_measureReal_Ici_gt hFinite hY.2
    have hBelow : BddBelow D₀ := by
      refine ⟨z,fun w hw => ?_⟩
      by_contra! hlt
      have hFin : ν t (Ici w) ≠ ∞ := ne_top_of_le_ne_top hFinite (measure_mono (subset_univ _))
      have h := measureReal_mono (μ := ν t) (Ici_subset_Ici.mpr hlt.le) hFin
      change (ν t).real (Ici w) = 0 at hw
      linarith only [h,hw,hz]
    unfold invertedHeight
    rw [if_pos rfl,if_pos rfl]
    change sInf D₁ = e (sInf D₀)
    rw [he]
    exact (e.map_csInf' (s := D₀) hBound hBelow).symm
  · let D₀ := {z : ℝ | y ≤ (ν t).real (Ici z)}
    let D₁ := {z : ℝ | y ≤ (tallTranslatedProcess ν c d t).real (Ici z)}
    have he : D₁ = e '' D₀ := by
      ext z
      change y ≤ (tallTranslatedProcess ν c d t).real (Ici z) ↔
        ∃ w ∈ D₀, w+h = z
      rw [tallTranslatedProcess_tail]
      constructor
      · intro hz
        exact ⟨z-h,hz,sub_add_cancel _ _⟩
      · rintro ⟨w,hw,rfl⟩
        change y ≤ (ν t).real (Ici w) at hw
        simpa only [h,add_sub_cancel_right] using hw
    obtain ⟨z,hz⟩ := exists_measureReal_Ici_gt hFinite hY.2
    rw [invertedHeight_of_pos _ hy,invertedHeight_of_pos _ hy]
    change sSup D₁ = e (sSup D₀)
    rw [he,← e.map_csSup' ⟨z,hz.le⟩ (bddAbove_upperTailQuantile_level hFinite hy)]

/-- A uniform enlarged boundary constant after centring either endpoint. -/
def tallRectangleCenterBound (U D : ℝ) : ℝ :=
  10+2*U+U*(1+D)^(3/2:ℝ)

theorem tallRectangleEndpointProfile_center
    {L U D : ℝ} {G : ℝ → ℝ} (hL : 1 ≤ L) (hU : 0 ≤ U) (hD : 0 ≤ D)
    (hTop : -D ≤ G 0) (hG : TallRectangleEndpointProfile L U G) :
    TallRectangleEndpointProfile L (tallRectangleCenterBound U D) (fun r => G r-G 0) := by
  let M := L^(3/2:ℝ)
  let H (r : ℝ) := G r-G 0
  let C := tallRectangleCenterBound U D
  let ν := tallRankProfileMeasure H M
  have hM : 0 < M := by dsimp [M]; positivity
  have hC : 0 ≤ C := by unfold C tallRectangleCenterBound; positivity
  have hC₂ : 2*U ≤ C := by
    unfold C tallRectangleCenterBound
    have hc : 0 ≤ U*(1+D)^(3/2:ℝ) := by positivity
    linarith only [hc]
  have hC₃ : U*(1+D)^(3/2:ℝ) ≤ C := by
    unfold C tallRectangleCenterBound
    linarith only [hU]
  have hUC : U ≤ C := by linarith only [hC₂,hU]
  have hM₀ : (0:ℝ) ∈ Icc 0 M := ⟨le_rfl,hM.le⟩
  have hH : AntitoneOn H (Icc 0 M) := fun _ hx _ hy h => sub_le_sub_right (hG.2.1 hx hy h) _
  have hCont : ContinuousOn H (Icc 0 M) := hG.1.sub continuousOn_const
  obtain ⟨hMass,hSupp,hTail,_,hInv⟩ := centered_tallRectangleEndpoint_chapter9 hL hU hD hTop hG
  have hRank (r s : ℝ) (hr : r ∈ Icc 0 M) (hs : s ∈ Icc 0 M) (hrs : r ≤ s) :
      H r-H s ≤ C*(s^(2/3:ℝ)-r^(2/3:ℝ)) := by
    have h := hG.2.2.2.1 r hr s hs hrs
    have hNon : 0 ≤ s^(2/3:ℝ)-r^(2/3:ℝ) :=
      sub_nonneg.mpr (Real.rpow_le_rpow hr.1 hrs (by norm_num))
    simpa only [H,sub_sub_sub_cancel_right] using h.trans (mul_le_mul_of_nonneg_right hUC hNon)
  refine ⟨hCont,hH,?_,fun r hr s hs hrs => hRank r s hr hs hrs,
    hMass,?_,?_,?_⟩
  · intro r hr
    have hlo := (hG.2.2.1 r hr).1
    have hhi := (hG.2.2.1 0 hM₀).2
    have hUL := mul_le_mul_of_nonneg_left hL hU
    have hCU := mul_le_mul_of_nonneg_right hC₂ (zero_le_one.trans hL)
    exact ⟨by change -C*L ≤ G r-G 0; nlinarith only [hlo,hhi,hUL,hCU],
      (sub_nonpos.mpr (hG.2.1 hM₀ hr hr.1)).trans hC⟩
  · apply measure_mono_null _ hSupp
    apply compl_subset_compl.mpr
    exact Icc_subset_Icc (by
      have h := mul_le_mul_of_nonneg_right hC₂ (zero_le_one.trans hL)
      linarith only [h]) hC
  · intro z hz
    exact (hTail z hz).trans (mul_le_mul_of_nonneg_right hC₃ (Real.rpow_nonneg (abs_nonneg _) _))
  · intro r s hr hrs hs
    have hr' : r ∈ Icc 0 M := ⟨hr,hrs.trans hs⟩
    have hs' : s ∈ Icc 0 M := ⟨hr.trans hrs,hs⟩
    change invertedHeight ν r-invertedHeight ν s ≤ _
    rw [invertedHeight_tallRankProfileMeasure hM hCont hH hr',
      invertedHeight_tallRankProfileMeasure hM hCont hH hs',add_zero]
    exact hRank r s hr' hs' hrs

/-- The centred process is itself the fixed-boundary limit for the two
centred endpoint profiles. -/
theorem tallFixedBridgeLimit_center
    (hLimits : HasTallFixedBridgeLimits) {L U D : ℝ} {m : ℕ} {G H : ℝ → ℝ}
    {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hm : 1 ≤ m) (hMass : L^(3/2:ℝ) = (m:ℝ))
    (hU : 0 ≤ U) (hD : 0 ≤ D) (hG0 : -D ≤ G 0) (hH0 : -D ≤ H 0)
    (hG : TallRectangleEndpointProfile L U G) (hH : TallRectangleEndpointProfile L U H)
    (hν : IsTallFixedBridgeLimit L G H ν) :
    IsTallFixedBridgeLimit L (fun r => G r-G 0) (fun r => H r-H 0)
      (tallTranslatedProcess ν (-G 0) (-H 0)) := by
  let C := tallRectangleCenterBound U D
  have hC : 0 ≤ C := by unfold C tallRectangleCenterBound; positivity
  obtain ⟨ν',hν'⟩ := hLimits L hL C hC _ _
    (tallRectangleEndpointProfile_center hL hU hD hG0 hG)
    (tallRectangleEndpointProfile_center hL hU hD hH0 hH)
  have hEq := tallFixedBridgeLimit_translate_unique hm hMass hG.2.1 hH.2.1 hν
    (show IsTallFixedBridgeLimit L (fun r => G r+(-G 0)) (fun r => H r+(-H 0)) ν' from hν')
  rw [hEq]
  exact hν'

end

end AggarwalHuang
