module

public import HalfSpaceKPZ.Polymer.OConnellYorOrderedOverlap

/-! # Summable bounds on the actual O'Connell–Yor replica moments -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private abbrev OyTimes (k : ℕ) := Fin k → ℝ

private theorem measurable_oyBridgeGapCountAgreement (m k : ℕ) (τ : Fin (m+2) → ℝ) :
    MeasurableSet (oyBridgeGapCountAgreement m k τ) := by
  have hCount (i : Fin (m+1)) :
      Measurable (fun u : OyTimes k ↦
        (Finset.univ.filter (fun j ↦ u j ∈ Ioo (τ i.castSucc) (τ i.succ))).card) := by
    have he : (fun u : OyTimes k ↦
        (Finset.univ.filter (fun j ↦ u j ∈ Ioo (τ i.castSucc) (τ i.succ))).card) =
        fun u ↦ ∑ j, (Ioo (τ i.castSucc) (τ i.succ)).indicator (fun _ ↦ (1:ℕ)) (u j) := by
      funext u
      simp only [Finset.card_eq_sum_ones,Finset.sum_filter,indicator_apply]
    rw [he]
    exact Finset.measurable_sum _ fun j _ ↦
      (measurable_const.indicator measurableSet_Ioo).comp (measurable_pi_apply j)
  have he : oyBridgeGapCountAgreement m k τ = ⋂ i : Fin (m+1),
      {uv : OyTimes k × OyTimes k |
        (Finset.univ.filter (fun j ↦ uv.1 j ∈ Ioo (τ i.castSucc) (τ i.succ))).card =
          (Finset.univ.filter (fun j ↦ uv.2 j ∈ Ioo (τ i.castSucc) (τ i.succ))).card} := by
    ext uv
    simp only [oyBridgeGapCountAgreement,Set.mem_ofPred_eq,Set.mem_iInter]
  rw [he]
  exact MeasurableSet.iInter (fun i ↦ measurableSet_eq_fun ((hCount i).comp measurable_fst)
    ((hCount i).comp measurable_snd))

private theorem integrableOn_oyReplicaOccupation {k : ℕ} (u v : Fin (k+2) → ℝ) (s t : ℝ) :
    IntegrableOn (oyReplicaOccupation u v) (Ioo s t) := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo s t)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ,Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hM : Measurable (oyReplicaOccupation u v) :=
    (measurable_oyReplicaOccupation k).comp
      (show Measurable (fun q : ℝ ↦ ((u,v),q)) from measurable_const.prodMk measurable_id)
  refine (integrable_const (1:ℝ)).mono' hM.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  have h := oyReplicaOccupation_nonneg_le_one u v q
  rw [Real.norm_of_nonneg h.1]
  exact h.2

private theorem integralOn_oyReplicaOccupation_eq_overlap {k : ℕ} {u v : OyTimes k}
    {s t : ℝ} (hst : s < t) (hu : u ∈ oyJumpSimplex k s t) :
    (∫ q in Ioo s t, oyReplicaOccupation (oyPathTimes s t u) (oyPathTimes s t v) q) =
      oyReplicaOverlap (oyPathTimes s t u) (oyPathTimes s t v) := by
  let y := oyPathTimes s t u
  let z := oyPathTimes s t v
  have hY := oyPathTimes_mem_lineEnsembleJumpTimes hst hu
  rw [← integral_indicator measurableSet_Ioo,
    ← integral_oyReplicaOccupation_eq_overlap (v := z) hY.1]
  apply integral_congr_ae
  exact ae_of_all _ fun q ↦ by
    by_cases hq : q ∈ Ioo s t
    · exact indicator_of_mem hq _
    · rw [indicator_of_notMem hq]
      symm
      unfold oyReplicaOccupation
      apply indicator_of_notMem
      rintro ⟨i,hi,_⟩
      exact hq ⟨(show s ≤ y i.castSucc from hY.2.1 ▸ hY.1 (Fin.zero_le _)).trans_lt hi.1,
        hi.2.trans_le (show y i.succ ≤ t from hY.2.2 ▸ hY.1 (Fin.le_last _))⟩

private theorem prod_oyReplicaOccupation_le_agreementIndicator (m k : ℕ) {s t : ℝ} (hst : s < t)
    {u v : OyTimes k} {c : OyTimes m} (hu : u ∈ oyJumpSimplex k s t) (hv : v ∈ oyJumpSimplex k s t)
    (hc : c ∈ oyJumpSimplex m s t) :
    (∏ i, oyReplicaOccupation (oyPathTimes s t u) (oyPathTimes s t v) (c i)) ≤
      (oyBridgeGapCountAgreement m k (oyPathTimes s t c)).indicator (fun _ ↦ 1) (u,v) := by
  by_cases h : ∀ i, oyReplicaSameLine (oyPathTimes s t u) (oyPathTimes s t v) (c i)
  · rw [indicator_of_mem (oyReplicaSameLine_at_every_cut_implies_gapAgreement hst hu hv hc h)]
    apply (Finset.prod_le_prod₀ (fun i _ ↦ (oyReplicaOccupation_nonneg_le_one _ _ (c i)).1)
      (fun i _ ↦ (oyReplicaOccupation_nonneg_le_one _ _ (c i)).2)).trans_eq
    simp
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have he : oyReplicaOccupation (oyPathTimes s t u) (oyPathTimes s t v) (c i) = 0 :=
      indicator_of_notMem hi _
    rw [Finset.prod_eq_zero (Finset.mem_univ i) he]
    exact indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- The expected ordered replica overlap powers are bounded by the
integrated cut-collision envelope. -/
theorem exists_integral_oyReplicaOverlap_pow_div_factorial_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (m k : ℕ), 0 < k → ∀ {s t : ℝ}, s < t →
      let μ := oyJumpLaw k s t
      (∫ uv, (oyReplicaOverlap (oyPathTimes s t uv.1) (oyPathTimes s t uv.2))^m/(m.factorial:ℝ)
        ∂μ.prod μ) ≤ ∫ c in oyJumpSimplex m s t, oyPoissonBridgeTimeEnvelope C k s t c := by
  obtain ⟨C,hC,hB⟩ := exists_oyJumpLaw_prod_gapCountAgreement_le_timeEnvelope
  refine ⟨C,hC,?_⟩
  intro m k hk s t hst μ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_oyJumpLaw k hst
  let ν : Measure (OyTimes m) := volume.restrict (oyJumpSimplex m s t)
  have : IsFiniteMeasure ν := by
    refine ⟨(Measure.restrict_apply_univ _).trans_lt ?_⟩
    exact (measure_mono (show oyJumpSimplex m s t ⊆ Set.pi Set.univ fun _ ↦ Icc s t
      from fun u hu i _ ↦ Ioo_subset_Icc_self (hu.2 i))).trans_lt
      ((isCompact_univ_pi fun _ : Fin m ↦ isCompact_Icc (a := s) (b := t)).measure_lt_top)
  let H (p : (OyTimes k × OyTimes k) × OyTimes m) :=
    ∏ i, oyReplicaOccupation (oyPathTimes s t p.1.1) (oyPathTimes s t p.1.2) (p.2 i)
  have mH : Measurable H := by
    apply Finset.univ.measurable_fun_prod
    intro i _
    exact (measurable_oyReplicaOccupation k).comp
      ((((continuous_oyPathTimes s t).measurable.comp measurable_fst.fst).prodMk
        ((continuous_oyPathTimes s t).measurable.comp measurable_fst.snd)).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
  have hH (p : (OyTimes k × OyTimes k) × OyTimes m) : 0 ≤ H p ∧ H p ≤ 1 := by
    refine ⟨Finset.prod_nonneg (fun i _ ↦ (oyReplicaOccupation_nonneg_le_one _ _ (p.2 i)).1),?_⟩
    exact (Finset.prod_le_prod₀ (fun i _ ↦ (oyReplicaOccupation_nonneg_le_one _ _ (p.2 i)).1)
      (fun i _ ↦ (oyReplicaOccupation_nonneg_le_one _ _ (p.2 i)).2)).trans_eq (by simp)
  have hI : Integrable H ((μ.prod μ).prod ν) :=
    (integrable_const (1:ℝ)).mono' mH.aestronglyMeasurable (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (hH p).1]
      exact (hH p).2)
  have hμ : ∀ᵐ u ∂μ, u ∈ oyJumpSimplex k s t :=
    Measure.ae_smul_measure (ae_restrict_mem (isOpen_oyJumpSimplex k s t).measurableSet) _
  have hPair : ∀ᵐ uv ∂μ.prod μ, uv.1 ∈ oyJumpSimplex k s t ∧ uv.2 ∈ oyJumpSimplex k s t :=
    ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hμ).and
      ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hμ)
  have hP : ∀ᵐ uv ∂μ.prod μ, (oyReplicaOverlap (oyPathTimes s t uv.1) (oyPathTimes s t uv.2))^m/(m.factorial:ℝ) =
      ∫ c, H (uv,c) ∂ν := by
    filter_upwards [hPair] with uv huv
    let f := oyReplicaOccupation (oyPathTimes s t uv.1) (oyPathTimes s t uv.2)
    have mf : Measurable f := (measurable_oyReplicaOccupation k).comp
      (show Measurable (fun q : ℝ ↦ ((oyPathTimes s t uv.1,oyPathTimes s t uv.2),q)) from
        measurable_const.prodMk measurable_id)
    have he := integral_oyJumpSimplex_prod m s t f mf (integrableOn_oyReplicaOccupation _ _ s t)
    have hD : (∫ q in Ioo s t, f q) =
        oyReplicaOverlap (oyPathTimes s t uv.1) (oyPathTimes s t uv.2) :=
      integralOn_oyReplicaOccupation_eq_overlap hst huv.1
    rw [hD] at he
    exact he.symm
  rw [integral_congr_ae hP]
  have hSwap : (∫ uv, (∫ c, H (uv,c) ∂ν) ∂μ.prod μ) =
      ∫ c, (∫ uv, H (uv,c) ∂μ.prod μ) ∂ν :=
    (integral_prod H hI).symm.trans (integral_prod_symm H hI)
  rw [hSwap]
  apply integral_mono_ae hI.integral_prod_right (integrableOn_oyPoissonBridgeTimeEnvelope C m k hst)
  filter_upwards [ae_restrict_mem (isOpen_oyJumpSimplex m s t).measurableSet] with c hc
  refine le_trans ?_ (hB m k hk hst c hc)
  let A := oyBridgeGapCountAgreement m k (oyPathTimes s t c)
  have mA : MeasurableSet A := measurable_oyBridgeGapCountAgreement m k _
  have hE : (∫ uv, A.indicator (fun _ ↦ (1:ℝ)) uv ∂μ.prod μ) = (μ.prod μ).real A := by
    rw [integral_indicator mA,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ]
  rw [← hE]
  apply integral_mono_ae
  · exact (integrable_const (1:ℝ)).mono' (mH.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun uv ↦ by rw [Real.norm_of_nonneg (hH (uv,c)).1]; exact (hH (uv,c)).2)
  · exact (integrable_const (1:ℝ)).indicator mA
  · filter_upwards [hPair] with uv huv
    exact prod_oyReplicaOccupation_le_agreementIndicator m k hst huv.1 huv.2 hc

/-- A uniform upper bound on the disorder scale gives a single summable
sequence of bounds for all finite bridge overlap coefficients. -/
theorem exists_summable_oyReplicaOverlap_moment_majorant (L : ℝ) (hL : 0 ≤ L) :
    ∃ F : ℕ → ℝ, Summable F ∧ ∀ (m k : ℕ), 0 < k → ∀ {s t : ℝ}, s < t →
      ∀ β : ℝ, β^2*((t-s)/√(k:ℝ)) ≤ L →
      let μ := oyJumpLaw k s t
      β^(2*m)*(∫ uv, (oyReplicaOverlap (oyPathTimes s t uv.1) (oyPathTimes s t uv.2))^m/(m.factorial:ℝ)
        ∂μ.prod μ) ≤ F m := by
  obtain ⟨C,hC,hB⟩ := exists_integral_oyReplicaOverlap_pow_div_factorial_le
  let g := Real.Gamma (1/2)
  let A := exp 1*C*g
  let F (m : ℕ) := A*(C*g*L)^m/Real.Gamma ((m:ℝ)/2+1/2)
  have hg : 0 < g := Gamma_pos_of_pos (by norm_num)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (exp_pos _).le hC.le) hg.le
  refine ⟨F,?_,?_⟩
  · simpa only [F,mul_div_assoc] using
      (summable_pow_div_Gamma_half_add (C*g*L) (mul_nonneg (mul_nonneg hC.le hg.le) hL)
        (by norm_num : 0 < (1/2:ℝ))).mul_left A
  · intro m k hk s t hst β hβ μ
    have h := hB m k hk hst
    dsimp only at h
    rw [integral_oyPoissonBridgeTimeEnvelope C m k hk hst] at h
    apply (mul_le_mul_of_nonneg_left h (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)).trans
    have he : (((m:ℝ)+1)/2) = (m:ℝ)/2+1/2 := by ring
    unfold F
    rw [he]
    calc
      _ = A*(C*g*(β^2*((t-s)/√(k:ℝ))))^m/Real.Gamma ((m:ℝ)/2+1/2) := by
        unfold A g
        simp only [mul_pow,← pow_mul,pow_succ]
        ring
      _ ≤ _ := by gcongr

end HalfSpaceKPZ.Polymer
