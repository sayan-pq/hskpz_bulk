import SixVertexJams.SampledRowLaw
import SixVertexJams.SampledRowGradient
import SixVertexJams.AFCurveDerivative
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Concentration under the sampled-row tilt

The differentiability of the limit gives a strictly negative
exponential rate for each of the four coordinate deviations.
-/

namespace SixVertexJams.Probe

open Set Filter
open scoped Topology

noncomputable section

theorem sampledRowEventMass_mono {n : ℕ} {p : SampledRow n → ℝ} (hp : ∀ x, 0 ≤ p x)
    {A B : Set (SampledRow n)} (h : A ⊆ B) :
    sampledRowEventMass p A ≤ sampledRowEventMass p B := by
  classical
  unfold sampledRowEventMass
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ A
  · simp [hx, h hx]
  · by_cases hy : x ∈ B <;> simp [hx, hy, hp x]

theorem sampledRowEventMass_union_le {n : ℕ} {p : SampledRow n → ℝ} (hp : ∀ x, 0 ≤ p x)
    (A B : Set (SampledRow n)) :
    sampledRowEventMass p (A ∪ B) ≤ sampledRowEventMass p A + sampledRowEventMass p B := by
  classical
  unfold sampledRowEventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;> simp [hx, hy, hp x]

theorem sampledRowEventMass_compl {n : ℕ} {p : SampledRow n → ℝ}
    (hSum : ∑ x, p x = 1) (A : Set (SampledRow n)) :
    sampledRowEventMass p Aᶜ = 1 - sampledRowEventMass p A := by
  classical
  apply (eq_sub_iff_add_eq).mpr
  unfold sampledRowEventMass
  rw [← Finset.sum_add_distrib, ← hSum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ A <;> simp [hx]

/-- The transform domain of Lemma 4.1. -/
def sampledRowTransformDomain : Set (ℝ × ℝ) :=
  Ioi (0 : ℝ) ×ˢ Iio (0 : ℝ)

theorem isOpen_sampledRowTransformDomain : IsOpen sampledRowTransformDomain :=
  isOpen_Ioi.prod isOpen_Iio

/-- A one-sided tilted concentration bound in any fixed direction. -/
theorem tiltedSampledRow_directional_tail (W : Weights) {J : ℝ × ℝ → ℝ}
    (hLim : ∀ θ ∈ sampledRowTransformDomain,
      Tendsto (fun n : ℕ => jointRowLogMoment W n θ.1 θ.2) atTop (𝓝 (J θ)))
    {θ : ℝ × ℝ} (hθ : θ ∈ sampledRowTransformDomain)
    {G : ℝ × ℝ →L[ℝ] ℝ} (hGrad : HasFDerivAt J G θ)
    (d : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      sampledRowEventMass (tiltedSampledRowMass (n := n) W θ.1 θ.2)
        {a | G d + ε ≤ d.1 * sampledHeight a + d.2 * sampledTime a} ≤
      Real.exp (-(n + 1 : ℝ) * c) := by
  let f (s : ℝ) := θ + s • d
  have hf : HasDerivAt f d 0 := by
    change HasDerivAt ((fun _ : ℝ => θ) + fun y => y • d) d 0
    have h := (hasDerivAt_const (0 : ℝ) θ).add ((hasDerivAt_id' (0 : ℝ)).smul_const d)
    simpa only [one_smul, zero_add] using h
  have hF0 : f 0 = θ := by simp [f]
  have hg : HasDerivAt (J ∘ f) (G d) 0 :=
    hGrad.comp_hasDerivAt_of_eq 0 hf hF0.symm
  have hClose : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s ∈ sampledRowTransformDomain :=
    (hf.continuousAt.tendsto.eventually (isOpen_sampledRowTransformDomain.eventually_mem
      (show f 0 ∈ sampledRowTransformDomain by rwa [hF0]))).filter_mono nhdsWithin_le_nhds
  have hDerivSmall : ∀ᶠ s : ℝ in 𝓝[>] 0,
      s⁻¹ * (J (f s) - J θ) < G d + ε / 2 := by
    have h := hg.tendsto_slope_zero_right.eventually
      (gt_mem_nhds (show G d < G d + ε / 2 by linarith))
    simpa only [Function.comp_apply, zero_add, smul_eq_mul, hF0] using h
  obtain ⟨s, hDom, hSlope, hs⟩ :=
    (hClose.and (hDerivSmall.and (self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioi 0))).exists
  have hsPos : 0 < s := hs
  have hSmall : J (f s) - J θ < s * (G d + ε / 2) := by
    rw [← div_eq_inv_mul] at hSlope
    exact ((div_lt_iff₀ hsPos).mp hSlope).trans_eq (mul_comm (G d + ε / 2) s)
  have hLimDiff := (hLim (f s) hDom).sub (hLim θ hθ)
  have hStrict : J (f s) - J θ < s * (G d + 3 * ε / 4) :=
    hSmall.trans (mul_lt_mul_of_pos_left (by linarith) hsPos)
  refine ⟨s * ε / 4, by positivity, ?_⟩
  filter_upwards [hLimDiff.eventually (gt_mem_nhds hStrict)] with n hn
  have hM := tiltedSampledRowEventMass_le W n θ.1 θ.2 (s * d.1) (s * d.2) (s * (G d + ε))
    {a | G d + ε ≤ d.1 * sampledHeight a + d.2 * sampledTime a}
    (by
      intro a ha
      have he : G d + ε ≤ d.1 * sampledHeight a + d.2 * sampledTime a := ha
      have hh := mul_le_mul_of_nonneg_left he hsPos.le
      linarith only [hh, show s * (d.1 * sampledHeight a + d.2 * sampledTime a) =
        (s * d.1) * sampledHeight a + (s * d.2) * sampledTime a by ring])
  refine hM.trans (Real.exp_le_exp.mpr ?_)
  have h₁ : (f s).1 = θ.1 + s * d.1 := rfl
  have h₂ : (f s).2 = θ.2 + s * d.2 := rfl
  change jointRowLogMoment W n (f s).1 (f s).2 - jointRowLogMoment W n θ.1 θ.2 <
    s * (G d + 3 * ε / 4) at hn
  rw [h₁, h₂] at hn
  have hE : jointRowLogMoment W n (θ.1 + s * d.1) (θ.2 + s * d.2) -
      jointRowLogMoment W n θ.1 θ.2 - s * (G d + ε) ≤ -(s * ε / 4) := by
    linarith only [hn, show s * (G d + 3 * ε / 4) - s * (G d + ε) = -(s * ε / 4) by ring]
  have hNonneg : 0 ≤ (n + 1 : ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left hE hNonneg,
    mul_neg (n + 1 : ℝ) (s * ε / 4), neg_mul (n + 1 : ℝ) (s * ε / 4)]

/-- The full sampled-row log-moment limit, with its regime-specific boundary energy. -/
def jointRowRateForRegime (P : Spectral.Parameters) (k h : ℝ) : ℝ :=
  if P.regime = .antiferroelectric then afJointRowRate P k h else continuousJointRowRate P k h

theorem tendsto_jointRowLogMoment (P : Spectral.Parameters) {θ : ℝ × ℝ}
    (hθ : θ ∈ sampledRowTransformDomain) :
    Tendsto (fun n : ℕ => jointRowLogMoment P.weights n θ.1 θ.2) atTop
      (𝓝 (jointRowRateForRegime P θ.1 θ.2)) := by
  have hDom (q : ℝ × ℝ) (hq : q ∈ ({θ} : Set (ℝ × ℝ))) : 0 < q.1 ∧ q.2 < 0 := by
    rcases mem_singleton_iff.mp hq with rfl
    exact hθ
  by_cases h : P.regime = .antiferroelectric
  · rw [jointRowRateForRegime, if_pos h]
    exact (tendstoUniformlyOn_afJointRowLogMoment P h {θ} isCompact_singleton hDom).tendsto_at
      (mem_singleton θ)
  · rw [jointRowRateForRegime, if_neg h]
    exact (tendstoUniformlyOn_continuousJointRowLogMoment P h {θ} isCompact_singleton hDom).tendsto_at
      (mem_singleton θ)

theorem hasFDerivAt_jointRowRate (P : Spectral.Parameters) {θ : ℝ × ℝ}
    (hθ : θ ∈ sampledRowTransformDomain) :
    HasFDerivAt (fun q : ℝ × ℝ => jointRowRateForRegime P q.1 q.2)
      (jointRowGradient P θ.1 θ.2) θ := by
  have hh : 0 < θ.1 ∧ θ.2 < 0 := hθ
  by_cases h : P.regime = .antiferroelectric
  · simp only [jointRowRateForRegime, if_pos h]
    exact hasFDerivAt_jointRowEnergyDifference P
      (fun u hu => by
        simpa only [Spectral.secantMeanAtTilt, Spectral.spectralMoment, pow_zero, one_mul,
          Spectral.secantPayoff] using Spectral.hasDerivAt_boundaryFreeEnergyCandidate_af P hu h)
      hh.1 hh.2
  · simp only [jointRowRateForRegime, if_neg h]
    exact hasFDerivAt_continuousJointRowRate P h hh.1 hh.2

/-- All four one-sided estimates hold at the same exponential scale. -/
theorem tiltedSampledRow_rectangle_concentration (P : Spectral.Parameters) {θ : ℝ × ℝ}
    (hθ : θ ∈ sampledRowTransformDomain) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      1 - sampledRowEventMass (tiltedSampledRowMass P.weights θ.1 θ.2)
        (sampledRowRectangle n (jointRowGradientAbscissa P θ.1 θ.2)
          (jointRowGradientHeight P θ.1 θ.2) ε) ≤ 4 * Real.exp (-(n + 1 : ℝ) * c) := by
  let W := P.weights
  let x := jointRowGradientAbscissa P θ.1 θ.2
  let y := jointRowGradientHeight P θ.1 θ.2
  let G := jointRowGradient P θ.1 θ.2
  let U (n : ℕ) : Set (SampledRow n) := {a | x + ε ≤ sampledHeight a}
  let L (n : ℕ) : Set (SampledRow n) := {a | -x + ε ≤ -sampledHeight a}
  let T (n : ℕ) : Set (SampledRow n) := {a | y + ε ≤ sampledTime a}
  let B (n : ℕ) : Set (SampledRow n) := {a | -y + ε ≤ -sampledTime a}
  let hTail (d : ℝ × ℝ) := tiltedSampledRow_directional_tail W
    (fun q hq => tendsto_jointRowLogMoment P hq) hθ (hasFDerivAt_jointRowRate P hθ) d hε
  have h₁ := hTail (1, 0)
  have h₂ := hTail (-1, 0)
  have h₃ := hTail (0, 1)
  have h₄ := hTail (0, -1)
  have hG (d : ℝ × ℝ) : G d = x * d.1 + y * d.2 := rfl
  obtain ⟨c₁, hc₁, h₁⟩ := h₁
  obtain ⟨c₂, hc₂, h₂⟩ := h₂
  obtain ⟨c₃, hc₃, h₃⟩ := h₃
  obtain ⟨c₄, hc₄, h₄⟩ := h₄
  let c := min (min c₁ c₂) (min c₃ c₄)
  refine ⟨c, lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄), ?_⟩
  filter_upwards [h₁, h₂, h₃, h₄] with n hn₁ hn₂ hn₃ hn₄
  let w := tiltedSampledRowMass (n := n) W θ.1 θ.2
  have hnn : ∀ a, 0 ≤ w a := fun a => (tiltedSampledRowMass_pos W θ.1 θ.2 a).le
  have hp (a : ℝ) (ha : c ≤ a) :
      Real.exp (-(n + 1 : ℝ) * a) ≤ Real.exp (-(n + 1 : ℝ) * c) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ha (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hUp : sampledRowEventMass w (U n) ≤ Real.exp (-(n + 1 : ℝ) * c₁) := by
    change sampledRowEventMass w {a | G (1, 0) + ε ≤ 1 * sampledHeight a + 0 * sampledTime a} ≤
      Real.exp (-(n + 1 : ℝ) * c₁) at hn₁
    simpa only [hG, U, Prod.fst, Prod.snd, zero_mul, one_mul, mul_zero, mul_one, add_zero] using hn₁
  have hLo : sampledRowEventMass w (L n) ≤ Real.exp (-(n + 1 : ℝ) * c₂) := by
    change sampledRowEventMass w {a | G (-1, 0) + ε ≤ -1 * sampledHeight a + 0 * sampledTime a} ≤
      Real.exp (-(n + 1 : ℝ) * c₂) at hn₂
    simpa only [hG, L, Prod.fst, Prod.snd, zero_mul, neg_one_mul, mul_neg, mul_one, mul_zero,
      add_zero] using hn₂
  have hTop : sampledRowEventMass w (T n) ≤ Real.exp (-(n + 1 : ℝ) * c₃) := by
    change sampledRowEventMass w {a | G (0, 1) + ε ≤ 0 * sampledHeight a + 1 * sampledTime a} ≤
      Real.exp (-(n + 1 : ℝ) * c₃) at hn₃
    simpa only [hG, T, Prod.fst, Prod.snd, zero_mul, one_mul, mul_zero, mul_one, zero_add] using hn₃
  have hBot : sampledRowEventMass w (B n) ≤ Real.exp (-(n + 1 : ℝ) * c₄) := by
    change sampledRowEventMass w {a | G (0, -1) + ε ≤ 0 * sampledHeight a + -1 * sampledTime a} ≤
      Real.exp (-(n + 1 : ℝ) * c₄) at hn₄
    simpa only [hG, B, Prod.fst, Prod.snd, zero_mul, neg_one_mul, mul_neg, mul_one, mul_zero,
      zero_add] using hn₄
  have hIncl : (sampledRowRectangle n x y ε)ᶜ ⊆ (U n ∪ L n) ∪ (T n ∪ B n) := by
    intro a ha
    by_contra! hn
    simp only [mem_union, not_or] at hn
    have ha₁ : sampledHeight a < x + ε := lt_of_not_ge hn.1.1
    have ha₂ : -sampledHeight a < -x + ε := lt_of_not_ge hn.1.2
    have ha₃ : sampledTime a < y + ε := lt_of_not_ge hn.2.1
    have ha₄ : -sampledTime a < -y + ε := lt_of_not_ge hn.2.2
    exact ha ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  rw [← sampledRowEventMass_compl (sum_tiltedSampledRowMass W n θ.1 θ.2)]
  apply (sampledRowEventMass_mono hnn hIncl).trans
  apply (sampledRowEventMass_union_le hnn _ _).trans
  have hA := sampledRowEventMass_union_le hnn (U n) (L n)
  have hB := sampledRowEventMass_union_le hnn (T n) (B n)
  have hc₁' : c ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hc₂' : c ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hc₃' : c ≤ c₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hc₄' : c ≤ c₄ := (min_le_right _ _).trans (min_le_right _ _)
  linarith only [hA, hB, hUp.trans (hp _ hc₁'), hLo.trans (hp _ hc₂'),
    hTop.trans (hp _ hc₃'), hBot.trans (hp _ hc₄')]

/-- The tilted probability of a fixed rectangle around the gradient is
eventually at least one half. -/
theorem tiltedSampledRow_rectangle_eventually_half (P : Spectral.Parameters)
    {θ : ℝ × ℝ} (hθ : θ ∈ sampledRowTransformDomain) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤
      sampledRowEventMass (tiltedSampledRowMass P.weights θ.1 θ.2)
        (sampledRowRectangle n (jointRowGradientAbscissa P θ.1 θ.2)
          (jointRowGradientHeight P θ.1 θ.2) ε) := by
  obtain ⟨c, hc, h⟩ := tiltedSampledRow_rectangle_concentration P hθ hε
  have hNat : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop
  have hExp : Tendsto (fun n : ℕ => Real.exp (-(n + 1 : ℝ) * c)) atTop (𝓝 0) := by
    have hmul := hNat.atTop_mul_const hc
    simpa only [neg_mul] using Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)
  have hSmall := (hExp.const_mul (4 : ℝ)).eventually
    (gt_mem_nhds (show (4 : ℝ) * 0 < 1 / 2 by norm_num))
  filter_upwards [h, hSmall] with n hn hSn
  change 4 * Real.exp (-(n + 1 : ℝ) * c) < 1 / 2 at hSn
  linarith

/-- The lower log-rate bound (4.6) for any fixed positive rectangle around the
gradient, expressed as an eventual strict bound below its limiting exponent. -/
theorem sampledRowRectangle_eventually_log_lower (P : Spectral.Parameters) {θ : ℝ × ℝ}
    (hθ : θ ∈ sampledRowTransformDomain) {ε a : ℝ} (hε : 0 < ε)
    (ha : a < jointRowRateForRegime P θ.1 θ.2 -
      θ.1 * jointRowGradientAbscissa P θ.1 θ.2 -
      θ.2 * jointRowGradientHeight P θ.1 θ.2 - ε * (|θ.1| + |θ.2|)) :
    ∀ᶠ n : ℕ in atTop,
      let p := sampledRowEventMass (sampledRowMass P.weights)
        (sampledRowRectangle n (jointRowGradientAbscissa P θ.1 θ.2)
          (jointRowGradientHeight P θ.1 θ.2) ε)
      0 < p ∧ a < Real.log p / (n + 1 : ℝ) := by
  let x := jointRowGradientAbscissa P θ.1 θ.2
  let y := jointRowGradientHeight P θ.1 θ.2
  let cost := θ.1 * x + θ.2 * y + ε * (|θ.1| + |θ.2|)
  let K (n : ℕ) := jointRowLogMoment P.weights n θ.1 θ.2 - cost
  have hK : Tendsto K atTop (𝓝 (jointRowRateForRegime P θ.1 θ.2 - cost)) :=
    (tendsto_jointRowLogMoment P hθ).sub_const cost
  have hTiny : Tendsto (fun n : ℕ => Real.log (1 / 2) / (n + 1 : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, one_mul, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (Real.log (1 / 2))
  have h := hK.add hTiny
  rw [add_zero] at h
  have ha' : a < jointRowRateForRegime P θ.1 θ.2 - cost := by dsimp [cost, x, y]; linarith
  filter_upwards [tiltedSampledRow_rectangle_eventually_half P hθ hε,
    h.eventually (lt_mem_nhds ha')] with n hn hRate
  let p := sampledRowEventMass (sampledRowMass P.weights) (sampledRowRectangle n x y ε)
  let N : ℝ := n + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hL := sampledRowRectangle_lower P.weights n θ.1 θ.2 x y ε
  have hLower : Real.exp (N * K n) * (1 / 2 : ℝ) ≤ p := by
    have hMul := mul_le_mul_of_nonneg_left hn (Real.exp_nonneg (N * K n))
    exact hMul.trans (by convert hL using 3; unfold K cost N; ring)
  have hE : 0 < Real.exp (N * K n) * (1 / 2 : ℝ) := mul_pos (Real.exp_pos _) (by norm_num)
  have hp : 0 < p := hE.trans_le hLower
  have hLog := Real.log_le_log hE hLower
  rw [Real.log_mul (Real.exp_ne_zero _) (by norm_num), Real.log_exp] at hLog
  change 0 < p ∧ a < Real.log p / N
  refine ⟨hp, lt_of_lt_of_le hRate ?_⟩
  change K n + Real.log (1 / 2) / N ≤ Real.log p / N
  apply (le_div_iff₀ hN).mpr
  rw [add_mul, div_mul_cancel₀ _ hN.ne']
  linarith

end

end SixVertexJams.Probe
