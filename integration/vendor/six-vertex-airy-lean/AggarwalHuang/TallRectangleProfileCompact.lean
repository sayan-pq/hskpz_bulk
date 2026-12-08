import AggarwalHuang.TallRectangleRankMeasure
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Finite covers of the continuum endpoint profiles

After removing the spacing slack, the inverses share a common modulus
in `r^(2/3)`. Arzelà–Ascoli gives finite approximating families directly
in the rank profile, and the same profile error controls the Lévy
tails of the induced measures.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction

noncomputable section

/-- Bounded rank profiles with the zero-slack spatial modulus. -/
def tallRectangleRegularProfiles (M a b U : ℝ) : Set ((Icc (0:ℝ) M) →ᵇ ℝ) :=
  {f | (∀ r, f r ∈ Icc a b) ∧ ∀ r s,
    dist (f r) (f s) ≤ U*dist ((r:ℝ)^(2/3:ℝ)) ((s:ℝ)^(2/3:ℝ))}

theorem isCompact_tallRectangleRegularProfiles (M a b U : ℝ) (hU : 0 ≤ U) :
    IsCompact (tallRectangleRegularProfiles M a b U) := by
  let R := Icc (0:ℝ) M
  let A := tallRectangleRegularProfiles M a b U
  letI : CompactSpace R := isCompact_iff_compactSpace.mp isCompact_Icc
  have hClosed : IsClosed A := by
    have hEq : A = (⋂ r : R, {f : R →ᵇ ℝ | f r ∈ Icc a b}) ∩
        ⋂ r : R, ⋂ s : R, {f : R →ᵇ ℝ |
          dist (f r) (f s) ≤ U*dist ((r:ℝ)^(2/3:ℝ)) ((s:ℝ)^(2/3:ℝ))} := by
      ext f
      simp only [A,tallRectangleRegularProfiles,mem_inter_iff,mem_iInter,mem_setOf_eq]
      rfl
    rw [hEq]
    have hEval (r : R) : Continuous (fun f : R →ᵇ ℝ => f r) :=
      LipschitzWith.continuous (BoundedContinuousFunction.lipschitz_eval_const r)
    refine (isClosed_iInter fun r => isClosed_Icc.preimage ?_).inter
      (isClosed_iInter fun r => isClosed_iInter fun s => isClosed_le ?_ continuous_const)
    · exact hEval _
    · exact (hEval _).dist (hEval _)
  have hVals : ∀ (f : R →ᵇ ℝ) (r : R), f ∈ A → f r ∈ Icc a b :=
    fun f r hf => hf.1 r
  have he : Equicontinuous ((↑) : A → R → ℝ) := by
    intro r
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    have hC : ContinuousAt (fun r : R => (r:ℝ)^(2/3:ℝ)) r :=
      continuous_subtype_val.continuousAt.rpow_const (Or.inr (by norm_num))
    obtain ⟨δ,hδ,hQ⟩ := Metric.continuousAt_iff.mp hC (ε/(U+1)) (by positivity)
    refine ⟨δ,hδ,fun s hs f => ?_⟩
    rw [dist_comm]
    apply lt_of_le_of_lt (f.2.2 s r)
    have h := mul_le_mul_of_nonneg_left (hQ hs).le hU
    refine h.trans_lt ?_
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < U+1)).mpr
    nlinarith only [hε]
  exact BoundedContinuousFunction.arzela_ascoli₂ (Icc a b) isCompact_Icc A hClosed hVals he

/-- Any subclass of these profiles has a finite sup-norm net with
centers in the subclass. The subclass can impose the tail constraint
of Definition 16.2 without needing an additional closedness proof. -/
theorem finite_cover_tallRectangleRegularProfiles
    {M a b U ε : ℝ} {S : Set ((Icc (0:ℝ) M) →ᵇ ℝ)} (hU : 0 ≤ U)
    (hS : S ⊆ tallRectangleRegularProfiles M a b U) (hε : 0 < ε) :
    ∃ T ⊆ S, T.Finite ∧ ∀ f ∈ S, ∃ g ∈ T, ∀ r, |f r-g r| < ε := by
  have hT := (isCompact_tallRectangleRegularProfiles M a b U hU).totallyBounded.subset hS
  obtain ⟨T,hTS,hTF,hCover⟩ := Metric.finite_approx_of_totallyBounded hT ε hε
  refine ⟨T,hTS,hTF,fun f hf => ?_⟩
  obtain ⟨g,hg,hfg⟩ := mem_iUnion₂.mp (hCover hf)
  exact ⟨g,hg,fun r => by
    rw [← Real.dist_eq]
    exact (BoundedContinuousFunction.dist_coe_le_dist r).trans_lt hfg⟩

/-- Uniform proximity of rank profiles gives the horizontal Lévy
tail comparison of their pushforward measures. -/
theorem tallRankProfileMeasure_tail_of_supnorm
    {G H : ℝ → ℝ} {M δ : ℝ} (hM : 0 ≤ M)
    (hG : AntitoneOn G (Icc 0 M)) (hH : AntitoneOn H (Icc 0 M))
    (hClose : ∀ r ∈ Icc 0 M, |G r-H r| ≤ δ) (z : ℝ) :
    (tallRankProfileMeasure G M).real (Ici (z+δ)) ≤
      (tallRankProfileMeasure H M).real (Ici z) ∧
    (tallRankProfileMeasure H M).real (Ici z) ≤
      (tallRankProfileMeasure G M).real (Ici (z-δ)) := by
  have hGM := measurable_tallRankProfile_of_antitoneOn hM hG
  have hHM := measurable_tallRankProfile_of_antitoneOn hM hH
  have hVol (F : ℝ → ℝ) (z : ℝ) : volume {r | r ∈ Ioc 0 M ∧ z ≤ F r} ≠ ∞ :=
    ne_of_lt ((measure_mono (show {r | r ∈ Ioc 0 M ∧ z ≤ F r} ⊆ Ioc 0 M from fun _ h => h.1)).trans_lt
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))
  rw [tallRankProfileMeasure_tail hGM,tallRankProfileMeasure_tail hHM,tallRankProfileMeasure_tail hGM]
  constructor
  · apply measureReal_mono _ (hVol H z)
    rintro r ⟨hr,hzr⟩
    have h := (abs_le.mp (hClose r (Ioc_subset_Icc_self hr))).2
    exact ⟨hr,by linarith only [h,hzr]⟩
  · apply measureReal_mono _ (hVol G (z-δ))
    rintro r ⟨hr,hzr⟩
    have h := (abs_le.mp (hClose r (Ioc_subset_Icc_self hr))).1
    exact ⟨hr,by linarith only [h,hzr]⟩

end

end AggarwalHuang
