import AggarwalHuang.AiryTopRankConvergence

/-!
# From one-time void and factorial-moment convergence to top ranks
-/

namespace AggarwalHuang

open Filter Function MeasureTheory ProbabilityTheory Set
open SixVertexJams LineEnsemble Airy
open scoped ENNReal Topology

noncomputable section

def finiteTopRankObservation {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Fin k → ℝ :=
  fun j => if hj : j.val < n then x (Fin.rev ⟨j.val,hj⟩) else 0

theorem measurable_finiteTopRankObservation (n k : ℕ) :
    Measurable (finiteTopRankObservation (n := n) k) := by
  refine Measurable.of_eval fun j => ?_
  by_cases hj : j.val < n
  · simpa only [finiteTopRankObservation,dif_pos hj] using
      (measurable_pi_apply (Fin.rev ⟨j.val,hj⟩) : Measurable (fun x : Fin n → ℝ => x _))
  · simpa only [finiteTopRankObservation,dif_neg hj] using
      (measurable_const : Measurable (fun _ : Fin n → ℝ => (0:ℝ)))

theorem tendsto_finiteRankGridOccupation_test {n : ℕ → ℕ} (A : ProbabilityMeasure Ensemble)
    (ν : ∀ j, ProbabilityMeasure (Fin (n j) → ℝ)) (t : ℝ)
    (hVoid : ∀ S : Set ℝ, MeasurableSet S → (∃ a, ∀ x ∈ S, a ≤ x) →
      Tendsto (fun j => (ν j : Measure (Fin (n j) → ℝ)).real {x | ∀ i, x i ∉ S}) atTop
        (𝓝 ((A : Measure Ensemble).real {L | ∀ i, L i t ∉ S})))
    {J : Type*} [Fintype J] [DecidableEq J] (s : J → ℝ) (a : ℝ) (d : ℕ)
    (P : Finset (Fin (AiryCells.cellCount d) × Finset J) → Prop) :
    Tendsto (fun j => (ν j : Measure (Fin (n j) → ℝ)).real {x | P (rankGridOccupied x s a d)}) atTop
      (𝓝 ((A : Measure Ensemble).real {L | P (rankGridOccupied (fun i => L i t) s a d)})) := by
  let μ := (A : Measure Ensemble)
  let F (j : ℕ) (x : Fin (n j) → ℝ) := rankGridOccupied x s a d
  let H (L : Ensemble) := rankGridOccupied (fun i => L i t) s a d
  have hF (j : ℕ) (R : Finset (Fin (AiryCells.cellCount d) × Finset J)) :
      {x | F j x ⊆ R} = {x | ∀ i, x i ∉ rankGridExcludedRegion s a d R} := by
    ext x
    exact rankGridOccupied_subset_iff_void _ _ _ _ _
  have hH (R : Finset (Fin (AiryCells.cellCount d) × Finset J)) :
      {L | H L ⊆ R} = {L : Ensemble | ∀ i, L i t ∉ rankGridExcludedRegion s a d R} := by
    ext L
    exact rankGridOccupied_subset_iff_void _ _ _ _ _
  apply tendsto_finiteOccupation_test_of_lowerEvents (fun j => (ν j : Measure (Fin (n j) → ℝ))) μ F H
  · intro j R
    rw [hF]
    exact measurableSet_void measurable_pi_apply (measurableSet_rankGridExcludedRegion s a d R)
  · intro R
    rw [hH]
    exact measurableSet_void (fun i => measurable_eval i t) (measurableSet_rankGridExcludedRegion s a d R)
  · intro R
    simp_rw [hF,hH]
    exact hVoid _ (measurableSet_rankGridExcludedRegion s a d R)
      ⟨a,fun _ hx => (rankGridExcludedRegion_subset_Ioi s a d R hx).le⟩

theorem tendsto_finiteTopRankCDF {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (A : ProbabilityMeasure Ensemble) (hA : IsStationaryAiryLaw (A : Measure Ensemble))
    (ν : ∀ j, ProbabilityMeasure (Fin (n j) → ℝ)) (t : ℝ)
    (hMon : ∀ j, ∀ᵐ x ∂(ν j : Measure (Fin (n j) → ℝ)), Monotone x)
    (hVoid : ∀ S : Set ℝ, MeasurableSet S → (∃ a, ∀ x ∈ S, a ≤ x) →
      Tendsto (fun j => (ν j : Measure (Fin (n j) → ℝ)).real {x | ∀ i, x i ∉ S}) atTop
        (𝓝 ((A : Measure Ensemble).real {L | ∀ i, L i t ∉ S})))
    (error : ℕ → ℝ → ℕ → ℝ)
    (hError : ∀ a d, ∀ᶠ j in atTop,
      (ν j : Measure (Fin (n j) → ℝ)).real {x | rankGridBad x a d} ≤ error j a d)
    (hLim : ∀ a d, Tendsto (fun j => error j a d) atTop (𝓝 (airyRankGridError t a d)))
    {k : ℕ} (s : Fin k → ℝ) :
    Tendsto (fun j => (ν j : Measure (Fin (n j) → ℝ)).real {x | finiteTopRankObservation k x ≤ s}) atTop
      (𝓝 ((A : Measure Ensemble).real {L | ∀ i : Fin k, L i.val t ≤ s i})) := by
  classical
  obtain ⟨a,ha⟩ : ∃ a : ℝ, ∀ i : Fin k, a ≤ s i := by
    by_cases hk : Nonempty (Fin k)
    · letI := hk
      exact ⟨Finset.univ.inf' Finset.univ_nonempty s,fun i => Finset.inf'_le s (Finset.mem_univ i)⟩
    · exact ⟨0,fun i => (hk ⟨i⟩).elim⟩
  let P (d : ℕ) (R : Finset (Fin (AiryCells.cellCount d) × Finset (Fin k))) :=
    ∀ i : Fin k, (R.filter fun c => i ∈ c.2).card ≤ i.val
  let Q (d : ℕ) (L : Ensemble) := P d (rankGridOccupied (fun i => L i t) s a d)
  let H (j d : ℕ) (x : Fin (n j) → ℝ) := P d (rankGridOccupied x s a d)
  let μ := (A : Measure Ensemble)
  let U := μ.real {L | ∀ i : Fin k, L i.val t ≤ s i}
  let V (j : ℕ) := (ν j : Measure (Fin (n j) → ℝ)).real {x | finiteTopRankObservation k x ≤ s}
  have hU (d : ℕ) : |U - μ.real {L | Q d L}| ≤ airyRankGridError t a d := by
    refine (abs_measureReal_sub_le_of_ae_iff (B := {L | rankGridBad (fun i => L i t) a d}) ?_).trans
      (measureReal_airy_rankGridBad_le hA t a d)
    have hCount : ∀ᵐ L ∂μ, ∀ i : Fin k,
        airyCountAbove t (s i) L = (Nat.card {j : ℕ // s i < L j t}:ℝ≥0∞) :=
      ae_all_iff.mpr fun i => airyCountAbove_eq_nat_card hA t (s i)
    filter_upwards [hA.2.1,hCount] with L hL hN hGood
    unfold Q P
    apply forall_congr'
    intro i
    rw [rank_le_iff_count_le hL t (s i) i.val,hN i]
    norm_cast
    rw [rankGridCount_eq_countAbove _ _ _ _ (rankGridGood_upper hGood)
      (fun b _ _ => rankGridGood_unique hGood b) i (ha i)]
  have hV (j d : ℕ) (hk : k ≤ n j)
      (hBad : (ν j : Measure (Fin (n j) → ℝ)).real {x | rankGridBad x a d} ≤ error j a d) :
      |V j - (ν j : Measure (Fin (n j) → ℝ)).real {x | H j d x}| ≤ error j a d := by
    refine (abs_measureReal_sub_le_of_ae_iff (B := {x | rankGridBad x a d}) ?_).trans hBad
    filter_upwards [hMon j] with x hx hGood
    change (∀ i : Fin k, finiteTopRankObservation k x i ≤ s i) ↔ H j d x
    unfold H P
    apply forall_congr'
    intro i
    have hi : i.val < n j := i.isLt.trans_le hk
    unfold finiteTopRankObservation
    rw [dif_pos hi,increasingRank_le_iff_countAbove hx]
    rw [rankGridCount_eq_countAbove _ _ _ _ (rankGridGood_upper hGood)
      (fun b _ _ => rankGridGood_unique hGood b) i (ha i)]
  change Tendsto V atTop (𝓝 U)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hNear := (Metric.tendsto_nhds.mp (tendsto_airyRankGridError_zero t a)) (ε/4) (by positivity)
  obtain ⟨d,hd⟩ := hNear.exists
  have hd' : airyRankGridError t a d < ε/4 := by
    rw [Real.dist_eq,sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  have hMid : Tendsto (fun j => (ν j : Measure (Fin (n j) → ℝ)).real {x | H j d x}) atTop
      (𝓝 (μ.real {L | Q d L})) :=
    tendsto_finiteRankGridOccupation_test A ν t hVoid s a d (P d)
  have hNear' := (Metric.tendsto_nhds.mp (hLim a d)) (ε/4) (by positivity)
  have hNear'' := (Metric.tendsto_nhds.mp hMid) (ε/4) (by positivity)
  filter_upwards [hn.eventually (eventually_ge_atTop k),hError a d,hNear',hNear'']
    with j hjSize hjErr h₁ h₂
  rw [Real.dist_eq] at h₁ h₂ ⊢
  have h₃ := hV j d hjSize hjErr
  have h₄ := hU d
  calc
    |V j - U| ≤ |V j - (ν j : Measure (Fin (n j) → ℝ)).real {x | H j d x}| +
        |(ν j : Measure (Fin (n j) → ℝ)).real {x | H j d x} - μ.real {L | Q d L}| +
        |U - μ.real {L | Q d L}| := by
      have h := abs_sub_le (V j) ((ν j : Measure (Fin (n j) → ℝ)).real {x | H j d x}) U
      have h' := abs_sub_le ((ν j : Measure (Fin (n j) → ℝ)).real {x | H j d x}) (μ.real {L | Q d L}) U
      rw [abs_sub_comm (μ.real {L | Q d L}) U] at h'
      linarith only [h,h']
    _ < ε := by linarith only [h₁,h₂,h₃,h₄,hd',le_abs_self (error j a d - airyRankGridError t a d)]

end

end AggarwalHuang
