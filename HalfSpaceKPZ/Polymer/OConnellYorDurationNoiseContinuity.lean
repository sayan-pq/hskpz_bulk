module

public import HalfSpaceKPZ.Polymer.OConnellYorDurationNoise
public import HalfSpaceKPZ.Polymer.L2PullbackContinuity
public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingWickShear

/-! # Limit of the physical noise transform for varying duration -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private def durationLimitPoint (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  oyCoalescingSpaceShear (-c) p

private theorem durationLimitPoint_apply (c : ℝ) (p : ℝ × ℝ) :
    durationLimitPoint c p = (p.1-c*p.2,p.2) := by
  simp only [durationLimitPoint,oyCoalescingSpaceShear,neg_mul,sub_eq_add_neg]

private theorem measurePreserving_durationLimitPoint (c : ℝ) :
    MeasurePreserving (durationLimitPoint c) volume volume :=
  measurePreserving_oyCoalescingSpaceShear (-c)

/-- The limiting physical shear on noise tests when the microscopic time
variation has centered scale `c`. -/
@[expose] def oyDurationLimitNoiseLinearIsometry (c : ℝ) : NoiseTests →ₗᵢ[ℝ] NoiseTests :=
  Lp.compMeasurePreservingₗᵢ ℝ (oyCoalescingSpaceShear (-c)) (measurePreserving_oyCoalescingSpaceShear (-c))

/-- The corresponding reindexing of random variables on white noise. -/
@[expose] def oyDurationLimitWhiteNoiseLinearIsometry (c : ℝ) :
    Lp ℝ 2 whiteNoiseLaw →ₗᵢ[ℝ] Lp ℝ 2 whiteNoiseLaw :=
  Lp.compMeasurePreservingₗᵢ ℝ (reindexWhiteNoise (measurePreserving_oyCoalescingSpaceShear (-c)))
    (measurePreserving_reindexWhiteNoise (measurePreserving_oyCoalescingSpaceShear (-c)))

theorem oyDurationLimitWhiteNoiseLinearIsometry_gaussian (m : ℕ) {t : ℝ} (ht : 0 < t) (c x : ℝ) :
    oyDurationLimitWhiteNoiseLinearIsometry c (oyGaussianCoalescingWickLimit m t x ht) =
      oyGaussianCoalescingWickLimit m t (x-c*t) ht := by
  let he := measurePreserving_oyCoalescingSpaceShear (-c)
  change Lp.compMeasurePreserving (reindexWhiteNoise he) (measurePreserving_reindexWhiteNoise he)
    (oyGaussianCoalescingWickLimit m t x ht) = _
  simpa only [sub_eq_add_neg,neg_mul] using oyGaussianCoalescingWickLimit_shear m ht (-c) x

private theorem durationPoint_preimage_compact {α : ℕ → ℝ} (hα : ∀ N,0 < α N)
    (hA : Tendsto α atTop (𝓝 1)) {c : ℝ}
    (hC : Tendsto (fun N : ℕ ↦ √(N:ℝ)*(α N-1)) atTop (𝓝 c))
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) :
    ∃ B : Set (ℝ × ℝ), IsCompact B ∧ (durationLimitPoint c) ⁻¹' K ⊆ B ∧
      ∀ᶠ N : ℕ in atTop,(oyDurationPoint N (α N)) ⁻¹' K ⊆ B := by
  obtain ⟨R₀,hR₀⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let R := max R₀ 1
  let M := |c|+1
  let B := Metric.closedBall (0 : ℝ × ℝ) ((M+3)*R)
  have hR : 0 ≤ R := zero_le_one.trans (le_max_right _ _)
  have hM : 0 ≤ M := by positivity
  have hBall (p : ℝ × ℝ) {a d : ℝ} (ha : 0 < a) (ha₂ : a ≤ 2) (hd : |d| ≤ M)
      (hp : (p.1-d*(p.2/a),p.2/a) ∈ K) : p ∈ B := by
    let q : ℝ × ℝ := (p.1-d*(p.2/a),p.2/a)
    have hQ : ‖q‖ ≤ R := (hR₀ q hp).trans (le_max_left _ _)
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hQ
    have h₁ : p.1 = q.1+d*q.2 := by simp only [q]; ring
    have h₂ : p.2 = a*q.2 := by dsimp only [q]; field_simp [ha.ne']
    change dist p 0 ≤ (M+3)*R
    rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
    constructor
    · rw [h₁]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      nlinarith [mul_le_mul hd hQ.2 (abs_nonneg _) hM]
    · rw [h₂,abs_mul,abs_of_pos ha]
      nlinarith [mul_le_mul ha₂ hQ.2 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]
  refine ⟨B,isCompact_closedBall _ _,?_,?_⟩
  · intro p hp
    apply hBall p (a := 1) (d := c) (by norm_num) (by norm_num) (le_add_of_nonneg_right zero_le_one)
    change durationLimitPoint c p ∈ K at hp
    simpa only [div_one,durationLimitPoint_apply] using hp
  · filter_upwards [(hA.eventually_lt_const (by norm_num : (1:ℝ)<2)),
      ((continuous_abs.continuousAt.tendsto.comp hC).eventually_lt_const (lt_add_one |c|))] with N hAN hCN
    intro p hp
    exact hBall p (hα N) hAN.le hCN.le hp

/-- If the duration ratios tend to one and the diffusive time offsets
converge, the pathwise noise reindexing tends strongly to the limiting shear. -/
theorem tendsto_oyDurationNoiseLinearIsometry {α : ℕ → ℝ} (hα : ∀ N,0 < α N)
    (hA : Tendsto α atTop (𝓝 1)) {c : ℝ}
    (hC : Tendsto (fun N : ℕ ↦ √(N:ℝ)*(α N-1)) atTop (𝓝 c)) (f : NoiseTests) :
    Tendsto (fun N ↦ oyDurationNoiseLinearIsometry N (hα N) f) atTop (𝓝 (oyDurationLimitNoiseLinearIsometry c f)) := by
  have hE (N : ℕ) : Continuous (oyDurationPoint N (α N)) := by
    unfold oyDurationPoint
    fun_prop
  have hU : Continuous (durationLimitPoint c) := by unfold durationLimitPoint oyCoalescingSpaceShear; fun_prop
  have hPoint (p : ℝ × ℝ) : Tendsto (fun N ↦ oyDurationPoint N (α N) p) atTop (𝓝 (durationLimitPoint c p)) := by
    have hTime : Tendsto (fun N ↦ p.2/α N) atTop (𝓝 p.2) := by
      have h := (tendsto_const_nhds (x := p.2)).div hA one_ne_zero
      change Tendsto (fun N ↦ p.2/α N) atTop (𝓝 (p.2/(1:ℝ))) at h
      rwa [div_one] at h
    rw [durationLimitPoint_apply]
    exact (tendsto_const_nhds.sub (hC.mul hTime)).prodMk_nhds hTime
  have hWeight : Tendsto (fun N ↦ (√(α N))⁻¹) atTop (𝓝 1) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hA
    simp only [Real.sqrt_one] at h
    simpa only [Function.comp_apply,inv_one] using h.inv₀ one_ne_zero
  refine tendsto_weightedPullback_L2 (volume : Measure (ℝ × ℝ))
    (fun N ↦ oyDurationNoiseLinearIsometry N (hα N)) (oyDurationLimitNoiseLinearIsometry c)
    (fun N ↦ oyDurationPoint N (α N)) (durationLimitPoint c) (fun N ↦ (√(α N))⁻¹) 1
    hE hU hPoint hWeight (durationPoint_preimage_compact hα hA hC) ?_ ?_ f
  · intro N g hg
    have h := (quasiMeasurePreserving_oyDurationPoint N (hα N)).ae_eq_comp (MemLp.coeFn_toLp hg)
    exact (coeFn_oyDurationNoisePullback N (hα N) (hg.toLp g)).trans
      (h.mono fun _ hx ↦ congrArg ((√(α N))⁻¹ * ·) hx)
  · intro g hg
    let hQ := measurePreserving_durationLimitPoint c
    have h := hQ.quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp hg)
    change ⇑(Lp.compMeasurePreserving (durationLimitPoint c) hQ (hg.toLp g)) =ᵐ[volume] _
    exact (Lp.coeFn_compMeasurePreserving (hg.toLp g) hQ).trans (h.mono fun x hx ↦ by
      change (hg.toLp g) (durationLimitPoint c x) = 1*g (durationLimitPoint c x)
      rw [one_mul]
      exact hx)

theorem oyDurationLimitWhiteNoiseLinearIsometry_wick (c : ℝ) (f : NoiseTests) :
    oyDurationLimitWhiteNoiseLinearIsometry c (whiteNoiseWickExpL2 f) =
      whiteNoiseWickExpL2 (oyDurationLimitNoiseLinearIsometry c f) := by
  let he := measurePreserving_durationLimitPoint c
  let hR := measurePreserving_reindexWhiteNoise he
  let R := reindexWhiteNoise he
  let S := oyDurationLimitNoiseLinearIsometry c
  have hNorm : ‖S f‖ = ‖f‖ := S.norm_map f
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (whiteNoiseWickExpL2 f) hR,
    hR.quasiMeasurePreserving.ae_eq_comp (coeFn_whiteNoiseWickExpL2 f),coeFn_whiteNoiseWickExpL2 (S f),
    hR.quasiMeasurePreserving.ae_eq_comp (coeFn_whiteNoiseIntegral f),coeFn_whiteNoiseIntegral (S f)]
    with ω hA hB hC hD hE
  change Lp.compMeasurePreserving R hR (whiteNoiseWickExpL2 f) ω = _
  rw [hA,hB,hC]
  change whiteNoiseIntegral f (R ω) = R ω f at hD
  change exp (whiteNoiseIntegral f (R ω)-‖f‖^2/2) = exp (whiteNoiseIntegral (S f) ω-‖S f‖^2/2)
  rw [hD,hE,hNorm]
  rfl

end HalfSpaceKPZ.Polymer
