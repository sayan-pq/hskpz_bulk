import AggarwalHuang.AiryLimitIntensity

/-!
# Determinantal correlations and path regularity of an edge weak limit
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams Airy LineEnsemble Brownian Dyson
open scoped ENNReal Topology

noncomputable section

theorem extendedAiryDeterminantal_of_weakSoftEdge {A : ProbabilityMeasure Ensemble}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hWeak : Tendsto (softEdgeEnsembleLaw ∘ φ) atTop (𝓝 A))
    (T : Finset ℝ) (k : ℕ) :
    let ν := Measure.pi fun _ : Fin k => finiteTimeIntensity T
    (∀ᵐ z ∂ν, 0 ≤ correlationDensity T k z) ∧
    ∀ f : (Fin k → T × ℝ) → ℝ≥0∞, Measurable f →
      (∫⁻ L, sumDistinctPoints T k L f ∂(A : Measure Ensemble)) =
        ∫⁻ z, f z*ENNReal.ofReal (correlationDensity T k z) ∂ν := by
  classical
  by_cases hT : T.Nonempty
  · obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hT)
    let e := (T.orderIsoOfFin hm).toEquiv
    have ht : StrictMono (fun i => (e i).val) := fun _ _ h =>
      (T.orderIsoOfFin hm).strictMono h
    refine ⟨ae_of_all _ (extendedAiryCorrelationDensity_nonneg e ht),fun f hf => ?_⟩
    rw [← lintegral_rankFactorialIntensity T k _ hf,rankFactorialIntensity_eq_of_weakSoftEdge hφ hWeak e ht]
    unfold airyCorrelationMeasure
    have hM : Measurable (fun z => ENNReal.ofReal (correlationDensity T k z)) :=
      ENNReal.measurable_ofReal.comp (measurable_correlationDensity T k)
    rw [lintegral_withDensity_eq_lintegral_mul _ hM hf]
    exact lintegral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  rw [Finset.not_nonempty_iff_eq_empty.mp hT]
  cases k with
  | zero =>
    have hD (z : Fin 0 → ((∅ : Finset ℝ) × ℝ)) : correlationDensity ∅ 0 z = 1 := by
      simp [correlationDensity]
    refine ⟨ae_of_all _ (fun z => hD z ▸ zero_le_one),fun f hf => ?_⟩
    let x : Fin 0 → ((∅ : Finset ℝ) × ℝ) := isEmptyElim
    let y : Fin 0 → ((∅ : Finset ℝ) × ℕ) := isEmptyElim
    have hSum (L : Ensemble) : sumDistinctPoints ∅ 0 L f = f x := by
      rw [sumDistinctPoints,tsum_eq_single y]
      · have hY : Function.Injective y := Function.injective_of_subsingleton _
        rw [if_pos hY]
        congr 1
        funext i
        exact Fin.elim0 i
      · intro z hz
        exact (hz (Subsingleton.elim z y)).elim
    simp_rw [hSum,hD,ENNReal.ofReal_one,mul_one]
    rw [lintegral_const,measure_univ,mul_one,Measure.pi_of_empty _ x,lintegral_dirac' _ hf]
  | succ k =>
    letI : IsEmpty (Fin (k+1) → ((∅ : Finset ℝ) × ℝ)) :=
      ⟨fun z => (Finset.notMem_empty _) (z 0).1.property⟩
    letI : IsEmpty (Fin (k+1) → ((∅ : Finset ℝ) × ℕ)) :=
      ⟨fun z => (Finset.notMem_empty _) (z 0).1.property⟩
    refine ⟨ae_of_all _ isEmptyElim,fun f _ => ?_⟩
    simp [sumDistinctPoints]

theorem ae_weaklyOrdered_weakSoftEdge {A : ProbabilityMeasure Ensemble}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hWeak : Tendsto (softEdgeEnsembleLaw ∘ φ) atTop (𝓝 A)) :
    ∀ᵐ L ∂(A : Measure Ensemble), ∀ j : ℕ, ∀ t : ℝ, L (j+1) t ≤ L j t := by
  apply ae_all_iff.mpr
  intro j
  let K : Set Ensemble := {L | ∀ t : ℝ, L (j+1) t ≤ L j t}
  have hK : IsClosed K := by
    have hE : K = ⋂ t : ℝ, {L : Ensemble | L (j+1) t ≤ L j t} := by ext; simp [K]
    rw [hE]
    exact isClosed_iInter fun t => isClosed_le
      ((continuous_eval_const t).comp (continuous_apply (j+1)))
      ((continuous_eval_const t).comp (continuous_apply j))
  have hFinite : ∀ᶠ n in atTop, (softEdgeEnsembleLaw (φ n) : Measure Ensemble) Kᶜ = 0 := by
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop (j+2)] with n hn
    rw [softEdgeEnsembleLaw,ProbabilityMeasure.map_apply' (hermitianBridgeFamilyLaw (φ n))
      (continuous_softEdgeEnsemble (φ n)).measurable.aemeasurable
      hK.measurableSet.compl]
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hermitianBridgeFamilyMeasure_ordered_ae (φ n)] with p hp
    change ¬ (softEdgeEnsemble (φ n) p ∉ K)
    apply not_not.mpr
    change ∀ t, softEdgeEnsemble (φ n) p (j+1) t ≤ softEdgeEnsemble (φ n) p j t
    intro t
    have h₁ : j < φ n := (show j < j+2 by omega).trans_le hn
    have h₂ : j+1 < φ n := (show j+1 < j+2 by omega).trans_le hn
    let u := bridgeUnitTimeOfStationary (t*hermiteEdgeStep (φ n))
    let α := (((φ n):ℝ)^(-(1/6:ℝ)))⁻¹
    simp only [softEdgeEnsemble,softEdgeCurve,ContinuousMap.coe_mk,Function.comp_def,softEdgeTopRankObservation,
      dif_pos h₁,dif_pos h₂]
    change α*((bridgeStationaryScale u)⁻¹*p (Fin.rev ⟨j+1,h₂⟩) u - 2*Real.sqrt (φ n)) ≤
      α*((bridgeStationaryScale u)⁻¹*p (Fin.rev ⟨j,h₁⟩) u - 2*Real.sqrt (φ n))
    apply mul_le_mul_of_nonneg_left _ (by unfold α; positivity)
    apply sub_le_sub_right
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    exact hp u (Fin.rev_le_rev.mpr (Nat.le_succ j))
  have hPort := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hWeak hK.isOpen_compl
  have hB := hPort.trans (liminf_le_of_frequently_le' (hFinite.mono fun _ h => h.le).frequently)
  exact ae_iff.mpr (nonpos_iff_eq_zero.mp hB)

theorem ae_locallyHolder_weakSoftEdge {A : ProbabilityMeasure Ensemble}
    {φ : ℕ → ℕ} (hWeak : Tendsto (softEdgeEnsembleLaw ∘ φ) atTop (𝓝 A)) :
    ∀ᵐ L ∂(A : Measure Ensemble), ∀ j r : ℕ, ∃ C ≥ 0,
      ∀ s ∈ Icc (-(r:ℝ)) r, ∀ t ∈ Icc (-(r:ℝ)) r,
        |L j t-L j s| ≤ C*|t-s|^(4/11:ℝ) := by
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro r
  let K : Set Ensemble := {L | ∃ C ≥ 0, L j ∉ pathHolderFailure r C}
  have hK : (A : Measure Ensemble) Kᶜ = 0 := by
    apply le_antisymm _ zero_le
    apply le_of_forall_gt
    intro ε hε
    obtain ⟨η,hη,hηε⟩ := exists_between hε
    obtain ⟨C,hC,hTail⟩ := exists_uniform_softEdgeCurveLaw_holder_tail j r hη
    let E := (fun L : Ensemble => L j) ⁻¹' pathHolderFailure r C
    have hE : IsOpen E := (isOpen_pathHolderFailure _ _).preimage (continuous_apply j)
    have hSub : Kᶜ ⊆ E := by
      intro L hL
      by_contra h' 
      exact hL ⟨C,hC,h'⟩
    have hFinite (n : ℕ) : (softEdgeEnsembleLaw (φ n) : Measure Ensemble) E ≤ η := by
      change (softEdgeEnsembleLaw (φ n) : Measure Ensemble)
        ((fun L : Ensemble => L j) ⁻¹' pathHolderFailure r C) ≤ η
      rw [← Measure.map_apply (measurable_pi_apply j) (isOpen_pathHolderFailure _ _).measurableSet,
        map_softEdgeEnsembleLaw_curve]
      exact hTail _
    exact ((measure_mono hSub).trans ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hWeak hE).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hFinite).frequently))).trans_lt hηε
  have h : ∀ᵐ L ∂(A : Measure Ensemble), L ∈ K := ae_iff.mpr hK
  filter_upwards [h] with L hL
  obtain ⟨C,hC,hL⟩ := hL
  refine ⟨C,hC,fun s hs t ht => le_of_not_gt ?_⟩
  exact fun g => hL ⟨s,hs,t,ht,g⟩

end

end AggarwalHuang
