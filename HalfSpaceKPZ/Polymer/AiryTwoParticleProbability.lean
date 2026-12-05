module

public import HalfSpaceKPZ.Polymer.AiryRankedFiniteLaws
public import HalfSpaceKPZ.Polymer.AiryIntervalRepulsion
public import HalfSpaceKPZ.Polymer.FredholmSecondDifference

/-! # From deletion Fredholm determinants to a two-particle probability -/

noncomputable section

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem extendedAiryCountFredholm_interval {k : ℕ} (t : Fin k → ℝ)
    (j : Fin k) (a b d : ℝ) :
    extendedAiryCountFredholm t (fun _ ↦ a) (fun p ↦ if p.1=j ∧ p.2 ≤ b then d else 0) =
      gramFredholmDet (ENNReal.ofReal d • volume.restrict (Ioc a b)) airyKernel := by
  let S : Set (Fin k × ℝ) := {p | p.1=j ∧ p.2 ≤ b}
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let q (x : ℝ) : Fin k × ℝ := (j,x)
  let ν := ENNReal.ofReal d • μ
  have mS : MeasurableSet S := (measurable_fst (measurableSet_singleton j)).inter
    (measurableSet_le measurable_snd measurable_const)
  have mq : Measurable q := measurable_const.prodMk measurable_id
  have hmap : μ.map q = (extendedAiryGapRegion (fun _ ↦ a)).restrict S := by
    unfold μ extendedAiryGapRegion
    rw [Measure.restrict_restrict mS]
    have hS : S ∩ {p : Fin k × ℝ | a < p.2} = {j} ×ˢ Ioc a b := by
      ext p
      simp only [S,mem_inter_iff,mem_ofPred_eq,mem_singleton_iff,mem_prod,Set.mem_Ioc]
      exact ⟨fun ⟨⟨h,hb⟩,ha⟩ ↦ ⟨h,ha,hb⟩,fun ⟨h,ha,hb⟩ ↦ ⟨⟨h,hb⟩,ha⟩⟩
    rw [hS,← Measure.prod_restrict,Measure.restrict_singleton,Measure.count_singleton,one_smul,
      Measure.dirac_prod]
  have hμ : (extendedAiryGapRegion (fun _ ↦ a)).withDensity
      (fun p ↦ ENNReal.ofReal (if p.1=j ∧ p.2 ≤ b then d else 0)) = ν.map q := by
    have hD : (fun p : Fin k × ℝ ↦ ENNReal.ofReal (if p.1=j ∧ p.2 ≤ b then d else 0)) =
        S.indicator (fun _ : Fin k × ℝ ↦ ENNReal.ofReal d) := by
      funext p
      by_cases hp : p.1=j ∧ p.2 ≤ b <;> simp [S,Set.indicator,hp]
    rw [hD,withDensity_indicator mS,withDensity_const,← hmap]
    exact (Measure.map_smul _ mq.aemeasurable).symm
  unfold extendedAiryCountFredholm
  rw [hμ]
  let _ : SigmaFinite ν := SMul.sigmaFinite d.toNNReal
  let _ : SigmaFinite (ν.map q) := (measurableEmbedding_prodMk_left j).sigmaFinite_map
  have h := gramFredholmDet_eq_of_measurePreserving (μ := ν) (ν := ν.map q) ⟨mq,rfl⟩
    (fun p p' ↦ extendedAiryKernel (t p.1) p.2 (t p'.1) p'.2)
    (measurable_extendedAiryKernel_at_labels t)
  simpa only [q,extendedAiryKernel_eq_airyKernel] using h.symm

private theorem measureReal_two_le_retention {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (N : Ω → ℕ) (mN : Measurable N) :
    μ.real {p | 1 < N p} ≤ 2*(1-2*(∫ p, (1/2:ℝ)^(N p) ∂μ)+(∫ p, (0:ℝ)^(N p) ∂μ)) := by
  let S := {p | 1 < N p}
  have mS : MeasurableSet S := measurableSet_lt measurable_const mN
  let f (p : Ω) := (1/2:ℝ)^(N p)
  let g (p : Ω) := (0:ℝ)^(N p)
  have iPow (b : ℝ) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) : Integrable (fun p ↦ b^(N p)) μ := by
    refine (integrable_const (1:ℝ)).mono' (((measurable_of_countable fun n : ℕ ↦ b^n).comp mN).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg hb₀ _)]
    exact pow_le_one₀ hb₀ hb₁
  have if₂ := (iPow (1/2) (by norm_num) (by norm_num)).const_mul (2:ℝ)
  have ig := iPow 0 le_rfl zero_le_one
  have hPt (p : Ω) : S.indicator (fun _ ↦ (1:ℝ)) p ≤ 2*(1-2*f p+g p) := by
    dsimp only [f,g]
    cases h : N p with
    | zero => norm_num [indicator_of_notMem (by simp [S,h] : p ∉ S)]
    | succ m =>
      cases m with
      | zero => norm_num [indicator_of_notMem (by simp [S,h] : p ∉ S)]
      | succ m =>
        rw [indicator_of_mem (by simp [S,h] : p ∈ S)]
        have hPow : (1/2:ℝ)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        norm_num [pow_succ]
        linarith
  have hInt := integral_mono ((integrable_const (1:ℝ)).indicator mS)
    ((((integrable_const (1:ℝ)).sub if₂).add ig).const_mul (2:ℝ)) hPt
  change (∫ p, S.indicator (fun _ ↦ (1:ℝ)) p ∂μ) ≤ (∫ p, 2*(1-2*f p+g p) ∂μ) at hInt
  have hAdd : (∫ p, 1-2*f p+g p ∂μ) = (∫ p, 1-2*f p ∂μ)+(∫ p, g p ∂μ) :=
    integral_add ((integrable_const (1:ℝ)).sub if₂) ig
  have hSub : (∫ p, 1-2*f p ∂μ) = (∫ _, (1:ℝ) ∂μ)-(∫ p, 2*f p ∂μ) :=
    integral_sub (integrable_const (1:ℝ)) if₂
  rw [integral_indicator_const (1:ℝ) mS,smul_eq_mul,mul_one,integral_const_mul,hAdd,hSub,
    integral_const_mul,integral_const,probReal_univ,smul_eq_mul,one_mul] at hInt
  exact hInt

/-- The upper limit of the probability of two points in a Hermite
soft-edge interval is bounded by the Airy deletion second difference. -/
theorem eventually_hermiteSoftEdge_two_in_interval {k : ℕ} (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) (j : Fin (k+1)) (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    ∀ᶠ n in atTop, (noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)).real
      {ω | ∃ i l : Fin (n+1), hermiteSoftEdgeConfiguration n ω j i ∈ Ioc a b ∧
        hermiteSoftEdgeConfiguration n ω j l ∈ Ioc a b ∧ i ≠ l} ≤
        2*(1-2*gramFredholmDet (ENNReal.ofReal (1/2) • μ) airyKernel+gramFredholmDet μ airyKernel)+ε := by
  classical
  intro μ
  let lab (p : Fin (k+1) × ℝ) : Fin 2 := if p.1=j ∧ p.2 ≤ b then 0 else 1
  have mLab : Measurable lab := Measurable.ite
    ((measurable_fst (measurableSet_singleton j)).inter (measurableSet_le measurable_snd measurable_const))
    measurable_const measurable_const
  let f (n : ℕ) := hermiteSoftEdgeCellCountLaw n t (fun _ ↦ a) ht lab mLab
  obtain ⟨Q,hQ,_⟩ := exists_tendsto_airyCellCountLaw_of_hermite t (fun _ ↦ a) ht
    (hermiteOccupiedSoftEdgeConvergence t).to_extended lab mLab
  let E : Set (Fin 2 → ℕ) := {x | 1 < x 0}
  have hE : IsClopen E := ⟨isClosed_discrete _,isOpen_discrete _⟩
  have hT : Tendsto (fun n ↦ (f n : Measure _).real E) atTop (𝓝 ((Q : Measure _).real E)) := by
    have hNull : (Q : Measure (Fin 2 → ℕ)) (frontier E) = 0 := by simp
    have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hQ hNull
    exact (ENNReal.tendsto_toReal (measure_ne_top (↑Q) E)).comp h
  have hG (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      (∫ x, v^(x 0) ∂(Q : Measure (Fin 2 → ℕ))) = gramFredholmDet (ENNReal.ofReal (1-v) • μ) airyKernel := by
    let z (c : Fin 2) := if c = 0 then v else 1
    have hz : ∀ c, z c ∈ Icc (0:ℝ) 1 := fun c ↦ by by_cases h : c=0 <;> simp [z,h,hv]
    have h := integral_airyCellCountLaw_eq_fredholm_of_tendsto t (fun _ ↦ a) ht
      (hermiteOccupiedSoftEdgeConvergence t).to_extended lab mLab Q hQ z hz
    have hDelete : (fun p ↦ 1-z (lab p)) = (fun p ↦ if p.1=j ∧ p.2 ≤ b then 1-v else 0) := by
      funext p
      by_cases hp : p.1=j ∧ p.2 ≤ b <;> simp [lab,z,hp]
    have hZ₀ : z 0 = v := by simp [z]
    have hZ₁ : z 1 = 1 := by norm_num [z]
    simpa only [Fin.prod_univ_two,hZ₀,hZ₁,one_pow,mul_one,hDelete,μ,
      extendedAiryCountFredholm_interval] using h
  have hBound := measureReal_two_le_retention (Q : Measure _) (fun x : Fin 2 → ℕ ↦ x 0) (measurable_pi_apply _)
  rw [hG (1/2) (by norm_num),hG 0 (by norm_num)] at hBound
  have he : (Q : Measure _).real E <
      2*(1-2*gramFredholmDet (ENNReal.ofReal (1/2) • μ) airyKernel+gramFredholmDet μ airyKernel)+ε := by
    norm_num at hBound
    exact hBound.trans_lt (lt_add_of_pos_right _ hε)
  filter_upwards [hT.eventually_lt_const he] with n hn
  refine le_trans ?_ hn.le
  change _ ≤ ((noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)).map
    (hermiteSoftEdgeCellCounts n (fun _ ↦ a) lab)).real E
  rw [map_measureReal_apply (measurable_hermiteSoftEdgeCellCounts n _ lab mLab) hE.2.measurableSet]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨i,l,hi,hl,hil⟩
  change 1 < hermiteSoftEdgeCellCounts n (fun _ ↦ a) lab ω 0
  unfold hermiteSoftEdgeCellCounts
  refine Finset.one_lt_card_iff.mpr ⟨(j,i),(j,l),?_,?_,fun h ↦ hil (congrArg Prod.snd h)⟩
  · simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨hi.1,by simp [lab,hi.2]⟩
  · simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨hl.1,by simp [lab,hl.2]⟩

/-- Two distinct ranked lines at the same time satisfy the interval
deletion bound after taking the soft-edge limit. -/
theorem airyRankedFiniteLaw_two_in_open_interval_le {k : ℕ} (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) (j : Fin (k+1)) (i : Fin 2 → ℕ) (hi : i 0 ≠ i 1) (a b : ℝ) :
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    (airyRankedFiniteLaw t ht (fun _ ↦ j) i : Measure (Fin 2 → ℝ)).real {p | ∀ u, p u ∈ Ioo a b} ≤
      2*(1-2*gramFredholmDet (ENNReal.ofReal (1/2) • μ) airyKernel+gramFredholmDet μ airyKernel) := by
  intro μ
  let P := airyRankedFiniteLaw t ht (fun _ ↦ j) i
  let E : Set (Fin 2 → ℝ) := {p | ∀ u, p u ∈ Ioo a b}
  let D := 2*(1-2*gramFredholmDet (ENNReal.ofReal (1/2) • μ) airyKernel+gramFredholmDet μ airyKernel)
  have hOpen : IsOpen E := by
    rw [show E = ⋂ u : Fin 2, (fun p : Fin 2 → ℝ ↦ p u) ⁻¹' Ioo a b by ext p; simp [E]]
    exact isOpen_iInter_of_finite fun u ↦ isOpen_Ioo.preimage (continuous_apply u)
  apply le_of_forall_pos_le_add
  intro ε hε
  have hP := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (tendsto_hermiteSoftEdgeRankedLaw t ht (fun _ ↦ j) i) hOpen
  have hMass : (P : Measure _ ) E ≤ ENNReal.ofReal (D+ε) := by
    refine hP.trans (liminf_le_of_frequently_le' ?_)
    apply Eventually.frequently
    have hRank : ∀ᶠ n in atTop, ∀ u, i u < n+1 := eventually_all.mpr fun u ↦
      (eventually_ge_atTop (i u)).mono fun n hn ↦ Nat.lt_succ_of_le hn
    filter_upwards [hRank,eventually_hermiteSoftEdge_two_in_interval t ht j a b hε] with n hn hCount
    let Y := hermiteSoftEdgeRankedObservation n (fun _ ↦ j) i
    let Q := noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)
    change (Q.map Y) E ≤ _
    rw [Measure.map_apply (measurable_hermiteSoftEdgeRankedObservation n (fun _ ↦ j) i) hOpen.measurableSet]
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    refine (measureReal_mono ?_).trans hCount
    intro ω hω
    let X := hermiteSoftEdgeConfiguration n ω j
    let σ := Tuple.sortDesc X
    let r (u : Fin 2) : Fin (n+1) := ⟨i u,hn u⟩
    have hMem (u : Fin 2) : X (σ (r u)) ∈ Ioc a b := by
      have hh : Y ω u ∈ Ioo a b := hω u
      have hEq : Y ω u = X (σ (r u)) := by simp [Y,hermiteSoftEdgeRankedObservation,hn,orderedConfiguration,r,σ,X]
      rw [hEq] at hh
      exact ⟨hh.1,hh.2.le⟩
    exact ⟨σ (r 0),σ (r 1),hMem 0,hMem 1,fun he ↦ hi (congrArg Fin.val (σ.injective he))⟩
  obtain ⟨n,hn⟩ := (eventually_hermiteSoftEdge_two_in_interval t ht j a b hε).exists
  have hNonneg : 0 ≤ D+ε := measureReal_nonneg.trans hn
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass).trans_eq (ENNReal.toReal_ofReal hNonneg)

/-- On a fixed lower-bounded half-line, two distinct Airy ranks being in
the same short interval has probability of order its fourth power. -/
theorem exists_airyRankedFiniteLaw_two_in_short_interval_le (L : ℝ) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ {k : ℕ} (t : Fin (k+1) → ℝ) (ht : StrictMono t)
      (j : Fin (k+1)) (i : Fin 2 → ℕ), i 0 ≠ i 1 → ∀ a b : ℝ, L ≤ a → a ≤ b → b-a ≤ δ →
      (airyRankedFiniteLaw t ht (fun _ ↦ j) i : Measure (Fin 2 → ℝ)).real
        {p | ∀ u, p u ∈ Ioo a b} ≤ C*(b-a)^4 := by
  obtain ⟨C,B,hC,hB,hTerm⟩ := exists_fredholmTerm_airy_short_interval_bound L
  let δ := (2*(B+1))⁻¹
  refine ⟨4*C*B,δ,by positivity,by unfold δ; positivity,?_⟩
  intro k t ht j i hi a b hLa hab hδ
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let M := B*(b-a)
  let G := C*B*(b-a)^4
  have hLen : 0 ≤ b-a := sub_nonneg.mpr hab
  have hM : 0 ≤ M := mul_nonneg hB hLen
  have hM₁ : M ≤ 1/2 := by
    have hP : 0 < 2*(B+1) := by positivity
    have hsmall : (b-a)*(2*(B+1)) ≤ 1 := (le_inv_mul_iff₀' hP).mp (by simpa only [δ,mul_one] using hδ)
    dsimp only [M]
    nlinarith only [hsmall,hLen]
  have hT (n : ℕ) : ‖fredholmTerm μ airyKernel (n+2)‖ ≤ G*M^n := by
    refine (hTerm n a b hLa hab).trans ((div_le_self (by positivity) ?_).trans_eq ?_)
    · exact_mod_cast Nat.factorial_pos (n+2)
    · unfold G M
      rw [pow_succ B,pow_add (b-a),mul_pow]
      ring
  have hF := gramFredholmDet_secondDifference_le_of_tail μ airyKernel hM
    (hM₁.trans_lt (by norm_num)) hT
  refine (airyRankedFiniteLaw_two_in_open_interval_le t ht j i hi a b).trans ?_
  calc
    _ ≤ 2*(G/(1-M)) := mul_le_mul_of_nonneg_left hF (by norm_num)
    _ ≤ 2*(G/(1/2)) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by dsimp [G]; positivity) (by norm_num) (by linarith)) (by norm_num)
    _ = _ := by unfold G; ring

end HalfSpaceKPZ.Polymer
