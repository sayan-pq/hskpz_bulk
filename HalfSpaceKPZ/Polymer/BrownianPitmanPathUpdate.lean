module

public import HalfSpaceKPZ.Polymer.BrownianPitmanHiddenAveraging
public import HalfSpaceKPZ.Probability.BrownianInteriorRecentering

/-! # Splitting the Brownian Pitman state at a deterministic time -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The running maximum over two adjacent intervals splits at their common
endpoint; the second Brownian path is recentered there. -/
theorem brownianRunningMaximum_add (u T : ℝ≥0) (p : C(ℝ≥0,ℝ)) :
    brownianRunningMaximum (u+T) p =
      max (brownianRunningMaximum u p) (p u + brownianRunningMaximum T (shiftedBrownianPath u p)) := by
  let a := brownianRunningMaximum u p
  let b := p u + brownianRunningMaximum T (shiftedBrownianPath u p)
  let c := brownianRunningMaximum (u+T) p
  change c = max a b
  have hm (t : ℝ≥0) (ht : t ≤ u+T) : p t ≤ c :=
    (brownianRunningMaximum_le_iff _ _ _).mp le_rfl t ht
  apply le_antisymm
  · apply (brownianRunningMaximum_le_iff _ _ _).2
    intro t ht
    by_cases htu : t ≤ u
    · exact ((brownianRunningMaximum_le_iff u p a).mp le_rfl t htu).trans (le_max_left _ _)
    · have hu : u ≤ t := le_of_not_ge htu
      have hs : t-u ≤ T := by
        rw [tsub_le_iff_right,add_comm]
        exact ht
      have h := (brownianRunningMaximum_le_iff T (shiftedBrownianPath u p) _).mp le_rfl (t-u) hs
      change p (u+(t-u))-p u ≤ _ at h
      rw [add_comm u,tsub_add_cancel_of_le hu] at h
      exact (show p t ≤ b by dsimp [b]; linarith only [h]).trans (le_max_right _ _)
  · apply max_le
    · exact (brownianRunningMaximum_le_iff u p c).2 fun t ht ↦ hm t (ht.trans le_self_add)
    · change p u + brownianRunningMaximum T (shiftedBrownianPath u p) ≤ c
      rw [add_comm,← le_sub_iff_add_le]
      apply (brownianRunningMaximum_le_iff _ _ _).2
      intro t ht
      change p (u+t)-p u ≤ c-p u
      exact sub_le_sub_right (hm _ (add_le_add_right ht u)) _

/-- The observed gap and hidden maximum at the next deterministic time are
the exact Pitman update driven by the shifted Brownian path. -/
theorem pitmanGapMaximumUpdate_shifted_eq (u T : ℝ≥0) (p : C(ℝ≥0,ℝ)) :
    pitmanGapMaximumUpdate T (brownianPitmanGap u p) (brownianRunningMaximum u p)
      (shiftedBrownianPath u p) =
      (brownianPitmanGap (u+T) p,brownianRunningMaximum (u+T) p) := by
  have he : 2*brownianRunningMaximum u p-brownianPitmanGap u p = p u := by
    unfold brownianPitmanGap
    ring
  unfold pitmanGapMaximumUpdate
  rw [he,← brownianRunningMaximum_add]
  apply Prod.ext
  · unfold brownianPitmanGap
    change 2*brownianRunningMaximum (u+T) p-(p u+(p (u+T)-p u)) =
      2*brownianRunningMaximum (u+T) p-p (u+T)
    ring
  · rfl

private theorem backwardRecentering_backwardRecentering_apply (u t : ℝ≥0) (p : C(ℝ≥0,ℝ)) :
    backwardRecenteringPath u (backwardRecenteringPath u p) t = p (min u t)-p 0 := by
  simp only [backwardRecenteringPath,ContinuousMap.coe_mk,min_self,tsub_self]
  rw [min_eq_right tsub_le_self,tsub_tsub_cancel_of_le (min_le_left _ _)]
  ring

/-- The full stopped past is independent of the recentered future Brownian
path. This permits repeated updates using any finite vector of past gaps. -/
theorem map_brownianPath_stopped_shifted_prod (u : ℝ≥0) :
    brownianPathLaw.map (fun p ↦ (stoppedBrownianPath u p,shiftedBrownianPath u p)) =
      (brownianPathLaw.map (stoppedBrownianPath u)).prod brownianPathLaw := by
  let J := backwardRecenteringPath u
  let H (p : C(ℝ≥0,ℝ)) := (shiftedBrownianPath u p,J p)
  let K (w : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) := (J w.2,w.1)
  have mJ : Measurable J := measurable_backwardRecenteringPath u
  have mH : Measurable H := (measurable_shiftedBrownianPath u).prodMk mJ
  have mK : Measurable K := (mJ.comp measurable_snd).prodMk measurable_fst
  have h0 : ∀ᵐ p ∂brownianPathLaw, p 0 = (0:ℝ) :=
    isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero
  have hJ : stoppedBrownianPath u =ᵐ[brownianPathLaw] J ∘ J := h0.mono fun p hp ↦ by
    ext t
    change p (min u t) = backwardRecenteringPath u (backwardRecenteringPath u p) t
    rw [backwardRecentering_backwardRecentering_apply,hp,sub_zero]
  have hGK : (fun p ↦ (stoppedBrownianPath u p,shiftedBrownianPath u p)) =ᵐ[brownianPathLaw] K ∘ H :=
    hJ.mono fun p hp ↦ Prod.ext hp rfl
  have hBack : brownianPathLaw.map J = brownianPathLaw.map (stoppedBrownianPath u) := by
    have h := congrArg (Measure.map Prod.snd) (map_BrownianPath_interior_branches u)
    rw [Measure.map_map measurable_snd mH,Measure.map_map measurable_snd
      (measurable_id.prodMap (measurable_stoppedBrownianPath u)),brownianPathPairLaw,
      show Prod.snd ∘ Prod.map (id : C(ℝ≥0,ℝ) → C(ℝ≥0,ℝ)) (stoppedBrownianPath u) =
        stoppedBrownianPath u ∘ Prod.snd by rfl,
      ← Measure.map_map (measurable_stoppedBrownianPath u) measurable_snd,Measure.map_snd_prod] at h
    change brownianPathLaw.map J = _ at h
    simpa only [measure_univ,one_smul] using h
  rw [Measure.map_congr hGK,← Measure.map_map mK mH,map_BrownianPath_interior_branches u,
    brownianPathPairLaw,← Measure.map_prod_map _ _ measurable_id (measurable_stoppedBrownianPath u),Measure.map_id]
  have hK : K = Prod.map J id ∘ Prod.swap := rfl
  rw [hK,← Measure.map_map (mJ.prodMap measurable_id) measurable_swap,Measure.prod_swap,
    ← Measure.map_prod_map _ _ mJ measurable_id,Measure.map_id,← hBack,
    Measure.map_map mJ mJ,← Measure.map_congr hJ,hBack]

end HalfSpaceKPZ.Polymer
