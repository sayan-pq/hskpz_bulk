module

public import HalfSpaceKPZ.Polymer.AiryTwoParticleProbability
public import HalfSpaceKPZ.Polymer.AiryIntervalLowerRepulsion
public import HalfSpaceKPZ.Polymer.AiryRankedOneTimeTails

/-! # A polynomial lower probability for two nearby Airy particles -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem measureReal_retention_le_two {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (N : Ω → ℕ) (mN : Measurable N) :
    1-2*(∫ p, (1/2:ℝ)^(N p) ∂μ)+(∫ p, (0:ℝ)^(N p) ∂μ) ≤ μ.real {p | 1 < N p} := by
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
  have hPt (p : Ω) : 1-2*f p+g p ≤ S.indicator (fun _ ↦ (1:ℝ)) p := by
    dsimp only [f,g]
    cases h : N p with
    | zero => norm_num [indicator_of_notMem (by simp [S,h] : p ∉ S)]
    | succ m =>
      cases m with
      | zero => norm_num [indicator_of_notMem (by simp [S,h] : p ∉ S)]
      | succ m =>
        rw [indicator_of_mem (by simp [S,h] : p ∈ S)]
        have hPow : 0 ≤ (1/2:ℝ)^(m+1+1) := pow_nonneg (by norm_num) _
        norm_num
  have hInt := integral_mono (((integrable_const (1:ℝ)).sub if₂).add ig)
    ((integrable_const (1:ℝ)).indicator mS) hPt
  change (∫ p, 1-2*f p+g p ∂μ) ≤ (∫ p, S.indicator (fun _ ↦ (1:ℝ)) p ∂μ) at hInt
  have hAdd : (∫ p, 1-2*f p+g p ∂μ) = (∫ p, 1-2*f p ∂μ)+(∫ p, g p ∂μ) :=
    integral_add ((integrable_const (1:ℝ)).sub if₂) ig
  have hSub : (∫ p, 1-2*f p ∂μ) = (∫ _, (1:ℝ) ∂μ)-(∫ p, 2*f p ∂μ) :=
    integral_sub (integrable_const (1:ℝ)) if₂
  rw [hAdd,hSub,integral_const_mul,integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_indicator_const (1:ℝ) mS, smul_eq_mul, mul_one] at hInt
  exact hInt

/-- The finite approximations put at least the quartic deletion bound on
the event of two edge particles in a short interval. -/
theorem exists_eventually_hermiteSoftEdge_two_near_origin_ge :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ s δ : ℝ, 0 < δ → δ ≤ ε →
      let t (_ : Fin 1) := s
      let ht : StrictMono t := fun x y h ↦ (h.ne (Subsingleton.elim x y)).elim
      ∀ᶠ n in atTop, c*δ^4 ≤ (noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)).real
        {ω | ∃ i l : Fin (n+1), hermiteSoftEdgeConfiguration n ω (0:Fin 1) i ∈ Ioc 0 δ ∧
          hermiteSoftEdgeConfiguration n ω (0:Fin 1) l ∈ Ioc 0 δ ∧ i ≠ l} := by
  obtain ⟨c,ε,hc,hε,hD⟩ := exists_airyGramFredholmDet_secondDifference_lower
  refine ⟨c/2,ε,by positivity,hε,?_⟩
  intro s δ hδ hδε t ht
  classical
  let lab (p : Fin 1 × ℝ) : Fin 2 := if p.1=0 ∧ p.2 ≤ δ then 0 else 1
  have mLab : Measurable lab := Measurable.ite
    ((measurable_fst (measurableSet_singleton 0)).inter (measurableSet_le measurable_snd measurable_const))
    measurable_const measurable_const
  let f (n : ℕ) := hermiteSoftEdgeCellCountLaw n t (fun _ ↦ 0) ht lab mLab
  obtain ⟨Q,hQ,_⟩ := exists_tendsto_airyCellCountLaw_of_hermite t (fun _ ↦ 0) ht
    (hermiteOccupiedSoftEdgeConvergence t).to_extended lab mLab
  let E : Set (Fin 2 → ℕ) := {x | 1 < x 0}
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) δ)
  have hE : IsClopen E := ⟨isClosed_discrete _,isOpen_discrete _⟩
  have hT : Tendsto (fun n ↦ (f n : Measure _).real E) atTop (𝓝 ((Q : Measure _).real E)) := by
    have hNull : (Q : Measure (Fin 2 → ℕ)) (frontier E) = 0 := by simp
    have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hQ hNull
    exact (ENNReal.tendsto_toReal (measure_ne_top (↑Q) E)).comp h
  have hG (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      (∫ x, v^(x 0) ∂(Q : Measure (Fin 2 → ℕ))) = gramFredholmDet (ENNReal.ofReal (1-v) • μ) airyKernel := by
    let z (i : Fin 2) := if i = 0 then v else 1
    have hz : ∀ i, z i ∈ Icc (0:ℝ) 1 := fun i ↦ by by_cases h : i=0 <;> simp [z,h,hv]
    have h := integral_airyCellCountLaw_eq_fredholm_of_tendsto t (fun _ ↦ 0) ht
      (hermiteOccupiedSoftEdgeConvergence t).to_extended lab mLab Q hQ z hz
    have hDelete : (fun p ↦ 1-z (lab p)) = (fun p ↦ if p.1=0 ∧ p.2 ≤ δ then 1-v else 0) := by
      funext p
      by_cases hp : p.1=0 ∧ p.2 ≤ δ <;> simp [lab,z,hp]
    have hZ₀ : z 0 = v := by simp [z]
    have hZ₁ : z 1 = 1 := by norm_num [z]
    simpa only [Fin.prod_univ_two,hZ₀,hZ₁,one_pow,mul_one,hDelete,μ,
      extendedAiryCountFredholm_interval] using h
  have hBound := measureReal_retention_le_two (Q : Measure _) (fun x : Fin 2 → ℕ ↦ x 0) (measurable_pi_apply _)
  rw [hG (1/2) (by norm_num),hG 0 (by norm_num)] at hBound
  rw [show 1-(1/2:ℝ) = 1/2 by norm_num, sub_zero, ENNReal.ofReal_one, one_smul] at hBound
  have he : c/2*δ^4 < (Q : Measure _).real E := by
    have hl : c*δ^4 ≤ (Q : Measure _).real E := (hD δ hδ hδε).trans hBound
    nlinarith only [hl,mul_pos hc (pow_pos hδ 4)]
  filter_upwards [hT.eventually_const_lt he] with n hn
  refine hn.le.trans ?_
  change ((noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)).map
    (hermiteSoftEdgeCellCounts n (fun _ ↦ 0) lab)).real E ≤ _
  rw [map_measureReal_apply (measurable_hermiteSoftEdgeCellCounts n _ lab mLab) hE.2.measurableSet]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  change 1 < hermiteSoftEdgeCellCounts n (fun _ ↦ 0) lab ω 0 at hω
  unfold hermiteSoftEdgeCellCounts at hω
  obtain ⟨i,j,hi,hj,hne⟩ := Finset.one_lt_card_iff.mp hω
  have hp (p : Fin 1 × Fin (n+1)) (hp : 0 < hermiteSoftEdgeConfiguration n ω p.1 p.2 ∧
      lab (p.1,hermiteSoftEdgeConfiguration n ω p.1 p.2) = 0) :
      hermiteSoftEdgeConfiguration n ω (0:Fin 1) p.2 ∈ Ioc 0 δ := by
    have hz : p.1 = 0 := Subsingleton.elim _ _
    have h₀ := hp.1
    have h₁ := hp.2
    rw [hz] at h₀ h₁
    refine ⟨h₀, ?_⟩
    by_cases h : hermiteSoftEdgeConfiguration n ω (0:Fin 1) p.2 ≤ δ
    · exact h
    · simp [lab,h] at h₁
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi hj
  refine ⟨i.2,j.2,hp i hi,hp j hj,fun he ↦ hne (Prod.ext (Subsingleton.elim _ _) he)⟩


/-- The number of particles in the rank prefix can be used in place of
the full count, with an exponentially small tail for points above the
fixed lower edge of the interval. -/
theorem exists_airyRankedProcessLaw_two_near_origin_ge :
    ∃ c ε D : ℝ, 0 < c ∧ 0 < ε ∧ 0 < D ∧ ∀ (N : ℕ) (s δ : ℝ), 0 < δ → δ ≤ ε →
      c*δ^4 ≤ airyRankedProcessLaw.real {x | ∃ i j : Fin N, i ≠ j ∧
        x (i.val,s) ∈ Icc 0 δ ∧ x (j.val,s) ∈ Icc 0 δ} + D / (2:ℝ)^(N+1) := by
  obtain ⟨c,ε,hc,hε,h⟩ := exists_eventually_hermiteSoftEdge_two_near_origin_ge
  let D := exp (∫ x in Ioi (-2:ℝ), airyKernel x x)
  refine ⟨c,ε,D,hc,hε,exp_pos _,?_⟩
  intro N s δ hδ hδε
  classical
  let t (_ : Fin 1) := s
  have ht : StrictMono t := fun _ _ h ↦ (h.ne (Subsingleton.elim _ _)).elim
  let F (x : ℕ × ℝ → ℝ) (i : Fin (N+1)) := x (i.val,s)
  have mF : Measurable F := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  let Q (n : ℕ) := noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)
  let ρ (n : ℕ) := hermiteSoftEdgeRankedLaw n t ht (fun _ : Fin (N+1) ↦ (0:Fin 1)) Fin.val
  let ρ₀ := airyRankedFiniteLaw t ht (fun _ : Fin (N+1) ↦ (0:Fin 1)) Fin.val
  let E : Set (Fin (N+1) → ℝ) := {y | ∃ i j : Fin N, i ≠ j ∧
    y i.castSucc ∈ Icc 0 δ ∧ y j.castSucc ∈ Icc 0 δ}
  let G : Set (Fin (N+1) → ℝ) := {y | -1 ≤ y (Fin.last N)}
  have hE : IsClosed E := by
    let Eij (i j : Fin N) : Set (Fin (N+1) → ℝ) :=
      {y | i ≠ j ∧ y i.castSucc ∈ Icc 0 δ ∧ y j.castSucc ∈ Icc 0 δ}
    rw [show E = ⋃ i, ⋃ j, Eij i j by ext y; simp [E,Eij]]
    apply isClosed_iUnion_of_finite
    intro i
    apply isClosed_iUnion_of_finite
    intro j
    by_cases hij : i = j
    · simp [Eij,hij]
    · have h₁ : Continuous (fun y : Fin (N+1) → ℝ ↦ y i.castSucc) := continuous_apply _
      have h₂ : Continuous (fun y : Fin (N+1) → ℝ ↦ y j.castSucc) := continuous_apply _
      rw [show Eij i j = ((fun y ↦ y i.castSucc) ⁻¹' Icc 0 δ) ∩
          ((fun y ↦ y j.castSucc) ⁻¹' Icc 0 δ) by ext y; simp [Eij,hij]]
      exact (isClosed_Icc.preimage h₁).inter (isClosed_Icc.preimage h₂)
  have hG : IsClosed G := isClosed_le continuous_const (continuous_apply _)
  have hEG : IsClosed (E ∪ G) := hE.union hG
  have hPre : ∀ᶠ n in atTop, c*δ^4 ≤ (ρ n : Measure _).real (E ∪ G) := by
    filter_upwards [eventually_ge_atTop N, h s δ hδ hδε] with n hn hN
    let Y := hermiteSoftEdgeRankedObservation n (fun _ : Fin (N+1) ↦ (0:Fin 1)) Fin.val
    have mY : Measurable Y := measurable_hermiteSoftEdgeRankedObservation n _ _
    unfold ρ
    rw [hermiteSoftEdgeRankedLaw_real n t ht _ _ hEG.measurableSet]
    change _ ≤ (Q n).real (Y ⁻¹' (E ∪ G))
    refine hN.trans (measureReal_mono ?_ (measure_ne_top _ _))
    rintro ω ⟨i,j,hi,hj,hij⟩
    by_cases hG' : Y ω ∈ G
    · exact Or.inr hG'
    · apply Or.inl
      let X := hermiteSoftEdgeConfiguration n ω (0:Fin 1)
      let σ := Tuple.sortDesc X
      let vN : Fin (n+1) := ⟨N, Nat.lt_succ_of_le hn⟩
      have hY (l : Fin (N+1)) :
          Y ω l = orderedConfiguration X (l.castLE (Nat.succ_le_succ hn)) := by
        have hl : l.val < n+1 := l.isLt.trans_le (Nat.succ_le_succ hn)
        simp [Y, hermiteSoftEdgeRankedObservation, hl, X, Fin.castLE]
      have hN₀ : orderedConfiguration X vN < -1 := by
        have hh : Y ω (Fin.last N) < -1 := lt_of_not_ge hG'
        rw [hY] at hh
        exact hh
      have hRank (u : Fin (n+1)) (hu : X u ∈ Ioc 0 δ) : (σ.symm u).val < N := by
        by_contra! hr
        have h₁ := antitone_orderedConfiguration X (show vN ≤ σ.symm u from hr)
        have h₂ : orderedConfiguration X (σ.symm u) = X u := by
          simpa only [orderedConfiguration, σ, Function.comp_apply] using congrArg X (σ.apply_symm_apply u)
        rw [h₂] at h₁
        linarith only [h₁,hN₀,hu.1]
      let i' : Fin N := ⟨(σ.symm i).val,hRank i hi⟩
      let j' : Fin N := ⟨(σ.symm j).val,hRank j hj⟩
      have hY' (u : Fin (n+1)) (hu : X u ∈ Ioc 0 δ) :
          Y ω (Fin.castSucc (⟨(σ.symm u).val,hRank u hu⟩ : Fin N)) = X u := by
        rw [hY]
        change X (σ ⟨(σ.symm u).val, _⟩) = X u
        rw [show (⟨(σ.symm u).val, _⟩ : Fin (n+1)) = σ.symm u from rfl, σ.apply_symm_apply]
      exact ⟨i',j',fun he ↦ hij (σ.symm.injective (Fin.ext (congrArg (fun a : Fin N ↦ a.val) he))),
        Ioc_subset_Icc_self ((hY' i hi).symm ▸ hi), Ioc_subset_Icc_self ((hY' j hj).symm ▸ hj)⟩
  have hLim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (tendsto_hermiteSoftEdgeRankedLaw t ht (fun _ : Fin (N+1) ↦ (0:Fin 1)) Fin.val) hEG
  have hL : ENNReal.ofReal (c*δ^4) ≤ (ρ₀ : Measure _) (E ∪ G) := by
    refine le_trans ?_ hLim
    apply le_limsup_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [hPre] with n hn
    exact (ENNReal.ofReal_le_ofReal hn).trans_eq ofReal_measureReal
  have hL' : c*δ^4 ≤ (ρ₀ : Measure _).real (E ∪ G) := by
    have h := ENNReal.toReal_mono (measure_ne_top _ _) hL
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hFm : airyRankedProcessLaw.map F = (ρ₀ : Measure _) :=
    airyRankedProcessLaw_map_eval t ht (fun _ : Fin (N+1) ↦ (0:Fin 1)) Fin.val
  have hFE : F ⁻¹' E = {x | ∃ i j : Fin N, i ≠ j ∧ x (i.val,s) ∈ Icc 0 δ ∧ x (j.val,s) ∈ Icc 0 δ} := by
    ext x; simp [F,E]
  have hFG : F ⁻¹' G ⊆ {x | -2 < x (N,s)} := by
    intro x hx
    change -1 ≤ x (N,s) at hx
    change -2 < x (N,s)
    linarith
  have hGG : (ρ₀ : Measure _).real G ≤ D/(2:ℝ)^(N+1) := by
    rw [← hFm,map_measureReal_apply mF hG.measurableSet]
    refine (measureReal_mono hFG).trans ?_
    apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^(N+1))).mpr
    exact (airyRankedProcessLaw_oneTime_tail_trace N s (-2)).2
  have hEE : (ρ₀ : Measure _).real E = airyRankedProcessLaw.real (F ⁻¹' E) := by
    rw [← hFm,map_measureReal_apply mF hE.measurableSet]
  rw [← hFE, ← hEE]
  exact hL'.trans ((measureReal_union_le E G).trans (add_le_add le_rfl hGG))

end HalfSpaceKPZ.Polymer
