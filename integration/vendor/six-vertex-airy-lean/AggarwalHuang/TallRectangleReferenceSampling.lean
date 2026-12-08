import AggarwalHuang.TallRectangleProfileCompact
import AggarwalHuang.TallRectangleUniformComparison

/-!
# Sampling the continuum endpoints

A descending continuum rank profile is sampled at the right end of
each empirical rank cell. A vanishing deterministic interpolation
makes the sampled endpoints strictly ordered even at an atom.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped Topology ENNReal

noncomputable section

/-- Strictly ordered quantile samples for (16.14). -/
def tallRankReferenceSample (G : ℝ → ℝ) (k n : ℕ) (i : Fin n) : ℝ :=
  G (tallRectangleRank k i.val)-tallRectangleRank k i.val/k

theorem tallRectangleRank_mem {k n : ℕ} (i : Fin n) :
    tallRectangleRank k i.val ∈ Icc (0:ℝ) ((n:ℝ)/k) := by
  unfold tallRectangleRank
  constructor
  · positivity
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
    exact_mod_cast i.isLt

theorem strictAnti_tallRankReferenceSample {G : ℝ → ℝ} {M : ℝ} {k n : ℕ}
    (hk : 0 < k) (hM : (n:ℝ)/k = M) (hG : AntitoneOn G (Icc 0 M)) :
    StrictAnti (tallRankReferenceSample G k n) := by
  intro i j hij
  have hRank : tallRectangleRank k i.val < tallRectangleRank k j.val := by
    apply div_lt_div_of_pos_right _ (by exact_mod_cast hk)
    exact_mod_cast (show i.val+1 < j.val+1 by omega)
  have hi := tallRectangleRank_mem (k := k) i
  have hj := tallRectangleRank_mem (k := k) j
  rw [hM] at hi hj
  have h := hG hi hj hRank.le
  have h' := div_lt_div_of_pos_right hRank (by exact_mod_cast hk : (0:ℝ) < k)
  change G (tallRectangleRank k j.val)-tallRectangleRank k j.val/k <
    G (tallRectangleRank k i.val)-tallRectangleRank k i.val/k
  linarith only [h,h']

/-- The quantile sampling in (16.14), restricted to the exact integer
ratios used by Proposition 16.3. -/
theorem eventually_tallRankReferenceSample_tailApprox
    {G : ℝ → ℝ} {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hG : AntitoneOn G (Icc 0 M)) (hC : ContinuousOn G (Icc 0 M)) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ ∀ n : ℕ, (n:ℝ)/k = M →
      StrictAnti (tallRankReferenceSample G k n) ∧
      TallTailApprox ε (tallEmpiricalTail k (tallRankReferenceSample G k n))
        (fun z => (tallRankProfileMeasure G M).real (Ici z)) := by
  have hUC := isCompact_Icc.uniformContinuousOn_of_continuous hC
  obtain ⟨δ,hδ,hClose⟩ := Metric.uniformContinuousOn_iff.mp hUC (ε/2) (half_pos hε)
  have hInv : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hEInv : ∀ᶠ k : ℕ in atTop, 1/(k:ℝ) < δ := hInv.eventually_lt_const hδ
  have hBound : Tendsto (fun k : ℕ => M*(1/(k:ℝ))) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using hInv.const_mul M
  filter_upwards [eventually_gt_atTop (0:ℕ),hEInv,hBound.eventually_le_const (half_pos hε)]
    with k hk hSmall hPert
  refine ⟨hk,fun n hn => ?_⟩
  let x := tallRankReferenceSample G k n
  have hX : StrictAnti x := strictAnti_tallRankReferenceSample hk hn hG
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hn' : 0 < n := by
    by_contra! h
    rw [show n=0 by omega,Nat.cast_zero,zero_div] at hn
    exact hM.ne' hn.symm
  have hI : AntitoneOn (invertedHeight (tallEmpiricalMeasure k x)) (Icc 0 M) := by
    rw [← hn]
    exact antitoneOn_invertedHeight_tallEmpiricalMeasure hk hn' hX.antitone
  have hNear (r : ℝ) (hr : r ∈ Icc 0 M) :
      |G r-invertedHeight (tallEmpiricalMeasure k x) r| ≤ ε := by
    obtain ⟨i,_,hri,hri',hEq⟩ := invertedHeight_tallEmpiricalMeasure_rank hk hn' hX.antitone
      (show r ∈ Icc 0 ((n:ℝ)/k) by rwa [hn])
    have hi := tallRectangleRank_mem (k := k) i
    rw [hn] at hi
    have hDist : dist r (tallRectangleRank k i.val) < δ := by
      rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hri)]
      exact (sub_le_iff_le_add.mpr (by simpa [add_comm] using hri')).trans_lt hSmall
    have hV := hClose r hr (tallRectangleRank k i.val) hi hDist
    rw [Real.dist_eq] at hV
    have hU : tallRectangleRank k i.val/(k:ℝ) ≤ ε/2 := by
      rw [div_eq_mul_inv,← one_div]
      exact (mul_le_mul_of_nonneg_right hi.2 (by positivity)).trans hPert
    rw [hEq]
    change |G r-(G (tallRectangleRank k i.val)-tallRectangleRank k i.val/k)| ≤ ε
    rw [sub_sub_eq_add_sub,add_sub_right_comm]
    exact (abs_add_le _ _).trans (by
      rw [abs_of_nonneg (div_nonneg hi.1 hk'.le)]
      linarith only [hV,hU])
  refine ⟨hX,fun z => ?_⟩
  have h := tallRankProfileMeasure_tail_of_supnorm hM.le hG hI hNear z
  rw [← hn,tallRankProfileMeasure_empirical_tail hk hn' hX.antitone,tallEmpiricalMeasure_tail,hn] at h
  exact ⟨(sub_le_self _ hε.le).trans h.1,h.2.trans (le_add_of_nonneg_right hε.le)⟩

end

end AggarwalHuang
