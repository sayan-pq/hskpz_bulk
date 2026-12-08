import AggarwalHuang.QuadraticCauchyTruncation

/-! # Bounds for symmetrically truncated integrals after subtracting a simple pole -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

theorem intervalIntegrable_symmetric_truncation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a q b η : ℝ} (hab : a ≤ b) (hη : 0 < η) (F : ℝ → E)
    (hF : ContinuousOn F (Icc a b \ {q})) :
    IntervalIntegrable (fun p => if η < |p-q| then F p else 0) volume a b := by
  let S : Set ℝ := {p | η < |p-q|}
  let K : Set ℝ := Icc a b ∩ {p | η ≤ |p-q|}
  have hAbs : Continuous (fun p : ℝ => |p-q|) := by fun_prop
  have hS : MeasurableSet S := measurableSet_lt measurable_const hAbs.measurable
  have hK : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  have hSub : K ⊆ Icc a b \ {q} := by
    rintro p ⟨hp,hGap⟩
    refine ⟨hp,?_⟩
    intro he
    change p=q at he
    change η ≤ |p-q| at hGap
    rw [he,sub_self,abs_zero] at hGap
    exact hη.not_ge hGap
  have hI : IntegrableOn F K := (hF.mono hSub).integrableOn_compact hK
  have hBase : IntegrableOn (S.indicator F) (Ioc a b) := by
    apply (integrable_indicator_iff hS).mpr
    unfold IntegrableOn
    rw [Measure.restrict_restrict hS]
    apply hI.mono_set
    intro p hp
    exact ⟨Ioc_subset_Icc_self hp.2, (show η < |p-q| from hp.1).le⟩
  change IntervalIntegrable (S.indicator F) volume a b
  exact ⟨hBase,by simp only [Ioc_eq_empty_of_le hab,integrableOn_empty]⟩

theorem integral_symmetric_truncation_eq_add_partitions {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a c q d b η : ℝ} (hac : a ≤ c) (hcq : c < q) (hqd : q < d) (hdb : d ≤ b)
    (hη : 0 < η) (F : ℝ → E) (hF : ContinuousOn F (Icc a b \ {q})) :
    (∫ p in Ioc a b, if η < |p-q| then F p else 0) =
      (∫ p in Ioc a c,if η < |p-q| then F p else 0)+
      (∫ p in Ioc c d,if η < |p-q| then F p else 0)+
      (∫ p in Ioc d b,if η < |p-q| then F p else 0) := by
  let G := fun p => if η < |p-q| then F p else 0
  have hcd := (hcq.trans hqd).le
  have hab := hac.trans (hcd.trans hdb)
  have hI := intervalIntegrable_symmetric_truncation hab hη F hF
  have hAc : IntervalIntegrable G volume a c := hI.mono_set (by
    rw [uIcc_of_le hac,uIcc_of_le hab]; exact Icc_subset_Icc le_rfl (hcd.trans hdb))
  have hCd : IntervalIntegrable G volume c d := hI.mono_set (by
    rw [uIcc_of_le hcd,uIcc_of_le hab]; exact Icc_subset_Icc hac hdb)
  have hDb : IntervalIntegrable G volume d b := hI.mono_set (by
    rw [uIcc_of_le hdb,uIcc_of_le hab]; exact Icc_subset_Icc (hac.trans hcd) le_rfl)
  simp only [←intervalIntegral.integral_of_le hab,←intervalIntegral.integral_of_le hac,
    ←intervalIntegral.integral_of_le hcd,←intervalIntegral.integral_of_le hdb]
  rw [intervalIntegral.integral_add_adjacent_intervals hAc hCd,
    intervalIntegral.integral_add_adjacent_intervals (hAc.trans hCd) hDb]

theorem integral_symmetric_truncation_eq_intervals {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a q b η : ℝ} (ha : a < q) (hb : q < b) (hη : 0 < η) (F : ℝ → E)
    (hF : ContinuousOn F (Icc a b \ {q})) :
    (∫ p in Ioc a b, if η < |p-q| then F p else 0) =
      (∫ p in a..q-min η (q-a), F p)+(∫ p in q+min η (b-q)..b, F p) := by
  let L := q-min η (q-a)
  let R := q+min η (b-q)
  have hLq : L < q := sub_lt_self _ (lt_min hη (sub_pos.mpr ha))
  have hqR : q < R := lt_add_of_pos_right _ (lt_min hη (sub_pos.mpr hb))
  have haL : a ≤ L := by dsimp only [L]; linarith only [min_le_right η (q-a)]
  have hRb : R ≤ b := by dsimp only [R]; linarith only [min_le_right η (b-q)]
  have hLC : ContinuousOn F (Icc a L) := hF.mono fun _ hp =>
    ⟨⟨hp.1,hp.2.trans (hLq.le.trans hb.le)⟩, (hp.2.trans_lt hLq).ne⟩
  have hRC : ContinuousOn F (Icc R b) := hF.mono fun _ hp =>
    ⟨⟨ha.le.trans (hqR.le.trans hp.1),hp.2⟩, (hqR.trans_le hp.1).ne'⟩
  have hLI : IntegrableOn F (Ioc a L) := (hLC.intervalIntegrable_of_Icc haL).1
  have hRI : IntegrableOn F (Ioc R b) := (hRC.intervalIntegrable_of_Icc hRb).1
  let U := Ioc a L ∪ Ioc R b
  have hUm : MeasurableSet U := measurableSet_Ioc.union measurableSet_Ioc
  have hInc : U ⊆ Ioc a b := by
    rintro p (hp|hp)
    · exact ⟨hp.1,hp.2.trans (hLq.le.trans hb.le)⟩
    · exact ⟨ha.trans (hqR.trans hp.1),hp.2⟩
  have hAE : ∀ᵐ p : ℝ ∂(volume.restrict (Ioc a b)), p ≠ q-η :=
    (ae_restrict_of_ae (ae_iff.mpr (by simp)))
  have hEq : (fun p => if η < |p-q| then F p else 0) =ᵐ[volume.restrict (Ioc a b)] U.indicator F := by
    filter_upwards [hAE,ae_restrict_mem measurableSet_Ioc] with p hne hp
    have hLower : p ∈ Ioc a L ↔ p < q-η := by
      rcases le_total η (q-a) with hm | hm
      · change (a < p ∧ p ≤ q-min η (q-a)) ↔ _
        rw [min_eq_left hm]
        exact ⟨fun h => lt_of_le_of_ne h.2 hne,fun h => ⟨hp.1,h.le⟩⟩
      · have hEqL : L = a := by dsimp only [L]; rw [min_eq_right hm]; ring
        rw [hEqL]
        exact ⟨fun h => (h.1.not_ge h.2).elim,fun h => False.elim (by linarith only [hp.1,h,hm])⟩
    have hUpper : p ∈ Ioc R b ↔ q+η < p := by
      rcases le_total η (b-q) with hm | hm
      · change (q+min η (b-q) < p ∧ p ≤ b) ↔ _
        rw [min_eq_left hm]
        exact ⟨And.left,fun h => ⟨h,hp.2⟩⟩
      · have hEqR : R = b := by dsimp only [R]; rw [min_eq_right hm]; ring
        rw [hEqR]
        exact ⟨fun h => (h.1.not_ge h.2).elim,fun h => False.elim (by linarith only [hp.2,h,hm])⟩
    have hMem : η < |p-q| ↔ p ∈ U := by
      dsimp only [U]
      rw [mem_union,hLower,hUpper,lt_abs]
      constructor <;> rintro (h|h)
      · right; linarith only [h]
      · left; linarith only [h]
      · right; linarith only [h]
      · left; linarith only [h]
    by_cases h : η < |p-q|
    · simp only [if_pos h,indicator_of_mem (hMem.mp h)]
    · simp only [if_neg h,indicator_of_notMem (fun hm => h (hMem.mpr hm))]
  calc
    _ = ∫ p in Ioc a b, U.indicator F p := integral_congr_ae hEq
    _ = ∫ p in U, F p := by
      rw [integral_indicator hUm,Measure.restrict_restrict hUm,inter_eq_left.mpr hInc]
    _ = _ := by
      rw [show U=Ioc a L ∪ Ioc R b from rfl,
        setIntegral_union (Ioc_disjoint_Ioc_of_le (hLq.le.trans hqR.le)) measurableSet_Ioc hLI hRI,
        ←intervalIntegral.integral_of_le haL,←intervalIntegral.integral_of_le hRb]

theorem norm_symmetric_truncated_integral_le_endpoint_log
    {a q b η M : ℝ} (ha : a < q) (hb : q < b) (hη : 0 < η) (hM : 0 ≤ M)
    (F : ℝ → ℂ) (hF : ContinuousOn F (Icc a b \ {q}))
    (hRegular : ∀ p ∈ Icc a b \ {q}, ‖F p-(((p-q:ℝ):ℂ)⁻¹)‖ ≤ M) :
    ‖∫ p in Ioc a b, if η < |p-q| then F p else 0‖ ≤
      M*(b-a)+|Real.log (b-q)-Real.log (q-a)| := by
  let L := q-min η (q-a)
  let R := q+min η (b-q)
  let G : ℝ → ℂ := fun p => (((p-q:ℝ):ℂ)⁻¹)
  let K : ℝ → ℂ := fun p => F p-G p
  have hLq : L < q := sub_lt_self _ (lt_min hη (sub_pos.mpr ha))
  have hqR : q < R := lt_add_of_pos_right _ (lt_min hη (sub_pos.mpr hb))
  have haL : a ≤ L := by dsimp only [L]; linarith only [min_le_right η (q-a)]
  have hRb : R ≤ b := by dsimp only [R]; linarith only [min_le_right η (b-q)]
  have hLeft : Icc a L ⊆ Icc a b \ {q} := fun _ hp =>
    ⟨⟨hp.1,hp.2.trans (hLq.le.trans hb.le)⟩, (hp.2.trans_lt hLq).ne⟩
  have hRight : Icc R b ⊆ Icc a b \ {q} := fun _ hp =>
    ⟨⟨ha.le.trans (hqR.le.trans hp.1),hp.2⟩, (hqR.trans_le hp.1).ne'⟩
  have hGC : ContinuousOn G (Icc a b \ {q}) := by
    apply ((continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn).inv₀
    intro p hp
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hp.2)
  have hKC : ContinuousOn K (Icc a b \ {q}) := hF.sub hGC
  have hEqL : (∫ p in a..L, F p)=(∫ p in a..L,K p)+(∫ p in a..L,G p) := by
    rw [←intervalIntegral.integral_add ((hKC.mono hLeft).intervalIntegrable_of_Icc haL)
      ((hGC.mono hLeft).intervalIntegrable_of_Icc haL)]
    simp only [K,sub_add_cancel]
  have hEqR : (∫ p in R..b, F p)=(∫ p in R..b,K p)+(∫ p in R..b,G p) := by
    rw [←intervalIntegral.integral_add ((hKC.mono hRight).intervalIntegrable_of_Icc hRb)
      ((hGC.mono hRight).intervalIntegrable_of_Icc hRb)]
    simp only [K,sub_add_cancel]
  have hBL : ‖∫ p in a..L, K p‖ ≤ M*(L-a) := by
    rw [←abs_of_nonneg (sub_nonneg.mpr haL)]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun p hp =>
      hRegular p (hLeft (Ioc_subset_Icc_self (by rwa [uIoc_of_le haL] at hp)))
  have hBR : ‖∫ p in R..b, K p‖ ≤ M*(b-R) := by
    rw [←abs_of_nonneg (sub_nonneg.mpr hRb)]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun p hp =>
      hRegular p (hRight (Ioc_subset_Icc_self (by rwa [uIoc_of_le hRb] at hp)))
  have hPole : (∫ p in a..L,G p)+(∫ p in R..b,G p)=
      ((Real.log (max η (b-q))-Real.log (max η (q-a)):ℝ):ℂ) := by
    simp only [G,←Complex.ofReal_inv,intervalIntegral.integral_ofReal,←Complex.ofReal_add]
    exact congrArg (fun x : ℝ => (x:ℂ)) (integral_symmetric_truncated_inv_eq_clamped_log ha hb hη)
  have hPL : ‖(∫ p in a..L,G p)+∫ p in R..b,G p‖ ≤ |Real.log (b-q)-Real.log (q-a)| := by
    rw [hPole,Complex.norm_real,Real.norm_eq_abs]
    exact abs_clamped_log_difference_le (sub_pos.mpr hb) (sub_pos.mpr ha) hη
  rw [integral_symmetric_truncation_eq_intervals ha hb hη F hF]
  change ‖(∫ p in a..L,F p)+(∫ p in R..b,F p)‖ ≤ _
  rw [hEqL,hEqR,add_add_add_comm]
  have hB := norm_add_le ((∫ p in a..L,K p)+(∫ p in R..b,K p))
    ((∫ p in a..L,G p)+(∫ p in R..b,G p))
  have hB' := norm_add_le (∫ p in a..L,K p) (∫ p in R..b,K p)
  have hLen := mul_le_mul_of_nonneg_left (show (L-a)+(b-R) ≤ b-a by linarith only [hLq,hqR]) hM
  linarith only [hB,hB',hBL,hBR,hPL,hLen]

end
end AggarwalHuang
