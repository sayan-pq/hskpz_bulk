module

public import HalfSpaceKPZ.Polymer.OConnellYorParabolicNoise
public import HalfSpaceKPZ.Polymer.L2PullbackContinuity

/-! # Strong continuity of the parabolic pullbacks on ordered tests -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem continuous_oyParabolicOrderScale (n : ℕ) (γ : ℝ) :
    Continuous (reindexOrderedPoints (oyParabolicSpaceTimeScale γ) n) := by
  unfold reindexOrderedPoints oyParabolicSpaceTimeScale
  fun_prop

private theorem oyParabolicOrderScale_preimage_compact (n : ℕ) {γ : ℝ} (hγ : 0 < γ)
    {α : ℕ → ℝ} (hα : Tendsto α atTop (𝓝 γ)) (K : Set (Fin n → ℝ × ℝ)) (hK : IsCompact K) :
    ∃ B : Set (Fin n → ℝ × ℝ), IsCompact B ∧
      (reindexOrderedPoints (oyParabolicSpaceTimeScale γ) n) ⁻¹' K ⊆ B ∧
      ∀ᶠ N in atTop, (reindexOrderedPoints (oyParabolicSpaceTimeScale (α N)) n) ⁻¹' K ⊆ B := by
  let X := Fin n → ℝ × ℝ
  let J := Icc (γ/2) (γ+1)
  let F (p : ℝ × X) (j : Fin n) : ℝ × ℝ := ((p.2 j).1/p.1,(p.2 j).2/p.1^2)
  let B := F '' (J ×ˢ K)
  have hNZ (p : ℝ × X) (hp : p ∈ J ×ˢ K) : p.1 ≠ 0 :=
    ((half_pos hγ).trans_le hp.1.1).ne'
  have hC : ContinuousOn F (J ×ˢ K) := by
    apply continuousOn_pi.mpr
    intro j
    have h1 : Continuous (fun p : ℝ × X ↦ (p.2 j).1) :=
      continuous_fst.comp ((continuous_apply j).comp continuous_snd)
    have h2 : Continuous (fun p : ℝ × X ↦ (p.2 j).2) :=
      continuous_snd.comp ((continuous_apply j).comp continuous_snd)
    exact (h1.continuousOn.div continuous_fst.continuousOn hNZ).prodMk
      (h2.continuousOn.div (continuous_fst.pow 2).continuousOn (fun p hp ↦ pow_ne_zero _ (hNZ p hp)))
  have hB : IsCompact B := (isCompact_Icc.prod hK).image_of_continuousOn hC
  have hPre (a : ℝ) (ha : a ∈ J) : (reindexOrderedPoints (oyParabolicSpaceTimeScale a) n) ⁻¹' K ⊆ B := by
    intro p hp
    let q := reindexOrderedPoints (oyParabolicSpaceTimeScale a) n p
    have ha₀ : 0 < a := (half_pos hγ).trans_le ha.1
    refine ⟨(a,q),⟨ha,hp⟩,?_⟩
    funext j
    change (a*(p j).1/a,a^2*(p j).2/a^2) = p j
    exact Prod.ext (mul_div_cancel_left₀ _ ha₀.ne') (mul_div_cancel_left₀ _ (pow_ne_zero _ ha₀.ne'))
  refine ⟨B,hB,hPre γ ⟨(half_lt_self hγ).le,(lt_add_one γ).le⟩,?_⟩
  filter_upwards [hα.eventually_const_lt (half_lt_self hγ),hα.eventually_lt_const (lt_add_one γ)]
    with N hN hN'
  exact hPre _ ⟨hN.le,hN'.le⟩

/-- Positive parabolic dilation ratios converging to a positive ratio
induce strong convergence on each ordered Wiener test. -/
theorem tendsto_oyParabolicOrderedWienerLinearIsometry (n : ℕ) {γ : ℝ} (hγ : 0 < γ)
    {α : ℕ → ℝ} (hα : ∀ N, 0 < α N) (hLim : Tendsto α atTop (𝓝 γ))
    (f : OrderedWienerTests n) :
    Tendsto (fun N ↦ oyParabolicOrderedWienerLinearIsometry n (hα N) f) atTop
      (𝓝 (oyParabolicOrderedWienerLinearIsometry n hγ f)) := by
  let X := Fin n → ℝ × ℝ
  let E (a : ℝ) : X → X := reindexOrderedPoints (oyParabolicSpaceTimeScale a) n
  let W (a : ℝ) := (oyParabolicNoiseWeight a)^n
  let T (a : ℝ) (ha : 0 < a) : Lp ℝ 2 (volume : Measure X) →ₗᵢ[ℝ] Lp ℝ 2 volume :=
    gaussianWeightedPullback volume (continuous_oyParabolicOrderScale n a).measurable
      (pow_pos (oyParabolicNoiseWeight_pos ha) n) (map_volume_oyParabolicOrderScale n ha)
  have hAt (a : ℝ) (ha : 0 < a) (g : X → ℝ) (hg : MemLp g 2 (volume : Measure X)) :
      ⇑(T a ha (hg.toLp g)) =ᵐ[volume] fun p ↦ W a*g (E a p) := by
    exact (coeFn_gaussianWeightedPullback _ _ _ _ (hg.toLp g)).trans
      (((quasiMeasurePreserving_oyParabolicOrderScale n ha).ae_eq_comp (MemLp.coeFn_toLp hg)).mono
        fun p hp ↦ congrArg (W a * ·) hp)
  have hE (p : X) : Tendsto (fun N ↦ E (α N) p) atTop (𝓝 (E γ p)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    exact (hLim.mul_const (p j).1).prodMk_nhds ((hLim.pow 2).mul_const (p j).2)
  have hW : Continuous W := (continuous_id.mul continuous_sqrt).pow n
  have hConv := tendsto_weightedPullback_L2 (volume : Measure X)
    (fun N ↦ T (α N) (hα N)) (T γ hγ) (fun N ↦ E (α N)) (E γ)
    (fun N ↦ W (α N)) (W γ) (fun N ↦ continuous_oyParabolicOrderScale n (α N))
    (continuous_oyParabolicOrderScale n γ) hE (hW.continuousAt.tendsto.comp hLim)
    (oyParabolicOrderScale_preimage_compact n hγ hLim)
    (fun N ↦ hAt (α N) (hα N)) (hAt γ hγ) f.val
  have hEq (a : ℝ) (ha : 0 < a) :
      (oyParabolicOrderedWienerLinearIsometry n ha f).val = T a ha f.val := by
    apply Lp.ext
    exact (coeFn_oyParabolicOrderedWienerLinearIsometry n ha f).trans
      (coeFn_gaussianWeightedPullback _ _ _ _ f.val).symm
  apply tendsto_subtype_rng.mpr
  convert hConv using 1
  · exact funext fun N ↦ hEq (α N) (hα N)
  · exact congrArg nhds (hEq γ hγ)

theorem oyParabolicOrderedWienerLinearIsometry_one (n : ℕ) (f : OrderedWienerTests n) :
    oyParabolicOrderedWienerLinearIsometry n (show 0 < (1:ℝ) from zero_lt_one) f = f := by
  apply Subtype.ext
  apply Lp.ext
  have h (z : Fin n → ℝ × ℝ) : reindexOrderedPoints (oyParabolicSpaceTimeScale 1) n z = z := by
    funext j
    simp [reindexOrderedPoints,oyParabolicSpaceTimeScale]
  simpa only [oyParabolicNoiseWeight,sqrt_one,mul_one,one_pow,one_mul,h] using
    coeFn_oyParabolicOrderedWienerLinearIsometry n (show 0 < (1:ℝ) from zero_lt_one) f

end HalfSpaceKPZ.Polymer
