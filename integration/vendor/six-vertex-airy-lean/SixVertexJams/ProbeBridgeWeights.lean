import SixVertexJams.ProbeConditionalLaw

/-!
# Uniform convergence of the scalar bridge prefix likelihood
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory ProbabilityTheory Brownian
open scoped Topology

noncomputable section

/-- A prefix displacement centered by its own mean and scaled on the full bridge scale. -/
def bridgePrefixPosition (W : Weights) (lam : ℝ) (l m e : ℕ) : ℝ :=
  ((e : ℝ) - (l : ℝ) * stepMean W lam) / probeBlockScale W lam (l + m)

/-- Limiting likelihood of the Gaussian increment remaining after the prefix. -/
def gaussianBridgeWeight (b r x : ℝ) : ℝ :=
  (gaussianDensity 1 ((b - x) / Real.sqrt r) / gaussianDensity 1 b) / Real.sqrt r

theorem gaussianDensity_pos {v : ℝ} (hv : 0 < v) (x : ℝ) : 0 < gaussianDensity v x :=
  div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))

theorem gaussianDensity_one_le_zero (x : ℝ) : gaussianDensity 1 x ≤ gaussianDensity 1 0 := by
  unfold gaussianDensity
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.exp_le_exp.mpr
  rw [zero_pow (by norm_num), neg_zero, zero_div]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num)

theorem continuous_gaussianBridgeWeight (b r : ℝ) : Continuous (gaussianBridgeWeight b r) := by
  unfold gaussianBridgeWeight gaussianDensity
  fun_prop

theorem gaussianBridgeWeight_nonneg (b : ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) : 0 ≤ gaussianBridgeWeight b r x :=
  (div_pos (div_pos (gaussianDensity_pos one_pos _) (gaussianDensity_pos one_pos _)) (Real.sqrt_pos.mpr hr)).le

theorem gaussianBridgeWeight_le (b r x : ℝ) :
    gaussianBridgeWeight b r x ≤ (gaussianDensity 1 0 / gaussianDensity 1 b) / Real.sqrt r :=
  div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (gaussianDensity_one_le_zero _)
      (gaussianDensity_pos one_pos _).le) (Real.sqrt_nonneg _)

private theorem standardizedEndpoint_remaining (W : Weights) {lam : ℝ} (hl : 0 < lam) (l m d e : ℕ)
    (hm : 0 < m) (he : e ≤ d) :
    standardizedEndpoint W lam m (d - e) =
      (standardizedEndpoint W lam (l + m) d - bridgePrefixPosition W lam l m e) /
        Real.sqrt ((m : ℝ) / (l + m : ℕ)) := by
  let ν := rowVariance ((W.c / W.b) ^ 2) lam
  have hν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr (rowVariance_pos (pow_pos (div_pos W.c_pos W.b_pos) _) hl)
  have hM : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have hN : 0 < Real.sqrt ((l + m : ℕ) : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < l + m))
  rw [standardizedEndpoint, standardizedEndpoint, bridgePrefixPosition, probeBlockScale,
    Real.sqrt_div (Nat.cast_nonneg m), Nat.cast_sub he]
  change (((d : ℝ) - (e : ℝ) - (m : ℝ) * stepMean W lam) / Real.sqrt (m : ℝ)) / Real.sqrt ν =
    ((((d : ℝ) - ((l + m : ℕ) : ℝ) * stepMean W lam) / Real.sqrt ((l + m : ℕ) : ℝ)) / Real.sqrt ν -
      ((e : ℝ) - (l : ℝ) * stepMean W lam) / (Real.sqrt ν * Real.sqrt ((l + m : ℕ) : ℝ))) /
      (Real.sqrt (m : ℝ) / Real.sqrt ((l + m : ℕ) : ℝ))
  field_simp [hν.ne', hM.ne', hN.ne']
  push_cast
  ring

private theorem endpointMass_ratio_eq_standardized (W : Weights) {lam : ℝ} (hl : 0 < lam)
    (l m d e : ℕ) (hm : 0 < m) (he : e ≤ d) :
    bridgePrefixWeight W lam l m d e =
      standardizedEndpointMass W lam m (d - e) *
        (standardizedEndpointMass W lam (l + m) d * Real.sqrt ((m : ℝ) / (l + m : ℕ)))⁻¹ := by
  let ν := rowVariance ((W.c / W.b) ^ 2) lam
  have hν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr (rowVariance_pos (pow_pos (div_pos W.c_pos W.b_pos) _) hl)
  have hM : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have hN : 0 < Real.sqrt ((l + m : ℕ) : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < l + m))
  have hD := endpointMass_pos W hl (by omega : 0 < l + m) d
  rw [bridgePrefixWeight, if_pos he, standardizedEndpointMass, standardizedEndpointMass, Real.sqrt_div (Nat.cast_nonneg m)]
  change _ = (Real.sqrt ν * (Real.sqrt (m : ℝ) * endpointMass W lam m (d - e))) *
    (Real.sqrt ν * (Real.sqrt ((l + m : ℕ) : ℝ) * endpointMass W lam (l + m) d) *
      (Real.sqrt (m : ℝ) / Real.sqrt ((l + m : ℕ) : ℝ)))⁻¹
  field_simp [hν.ne', hM.ne', hN.ne', hD.ne']

theorem eventually_bridgePrefixWeight_bdd (W : Weights) {K : Set ℝ} (hK : IsCompact K) (hPos : K ⊆ Ioi 0)
    (lam : ℕ → ℝ) (l m d : ℕ → ℕ) {b r : ℝ} (hr : 0 < r)
    (hLam : ∀ᶠ j in atTop, lam j ∈ K) (hm : Tendsto m atTop atTop)
    (hR : Tendsto (fun j => (m j : ℝ) / ((l j + m j : ℕ) : ℝ)) atTop (𝓝 r))
    (hB : Tendsto (fun j => standardizedEndpoint W (lam j) (l j + m j) (d j)) atTop (𝓝 b)) :
    ∃ C > 0, ∀ᶠ j in atTop, ∀ e : ℕ, bridgePrefixWeight W (lam j) (l j) (m j) (d j) e ≤ C := by
  have hN : Tendsto (fun j => l j + m j) atTop atTop := tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) hm
  have hD := tendsto_standardizedEndpointMass W hK hPos lam (fun j => l j + m j) d hLam hN hB
  have hFactor := (hD.mul hR.sqrt).inv₀ (mul_pos (gaussianDensity_pos one_pos b) (Real.sqrt_pos.mpr hr)).ne'
  let C₁ := gaussianDensity 1 0 + 1
  let C₂ := (gaussianDensity 1 b * Real.sqrt r)⁻¹ + 1
  have hC₁ : 0 < C₁ := add_pos (gaussianDensity_pos one_pos _) zero_lt_one
  have hC₂ : 0 < C₂ := add_pos (inv_pos.mpr (mul_pos (gaussianDensity_pos one_pos _) (Real.sqrt_pos.mpr hr))) zero_lt_one
  obtain ⟨N, hU⟩ := endpointMass_uniform_standardized_localLimit W hK hPos zero_lt_one
  have hFact := hFactor.eventually_lt_const (lt_add_of_pos_right _ zero_lt_one)
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  filter_upwards [hLam, hm.eventually_gt_atTop 0, hm.eventually_ge_atTop N, hFact] with j hj hjm hjN hF
  intro e
  by_cases he : e ≤ d j
  · rw [endpointMass_ratio_eq_standardized W (hPos hj) _ _ _ _ hjm he]
    have hM' : standardizedEndpointMass W (lam j) (m j) (d j - e) ≤ C₁ := by
      have h := (abs_lt.mp (hU (m j) hjN _ hj (d j - e))).2
      exact le_of_lt (by linarith only [h, gaussianDensity_one_le_zero (standardizedEndpoint W (lam j) (m j) (d j - e))])
    have hF' : (standardizedEndpointMass W (lam j) (l j + m j) (d j) * Real.sqrt ((m j : ℝ) / ((l j + m j : ℕ) : ℝ)))⁻¹ ≤ C₂ := hF.le
    have hPosD : 0 ≤ standardizedEndpointMass W (lam j) (l j + m j) (d j) := by
      unfold standardizedEndpointMass
      exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (endpointMass_nonneg W (hPos hj) _ _))
    exact mul_le_mul hM' hF'
      (inv_nonneg.mpr (mul_nonneg hPosD (Real.sqrt_nonneg _))) hC₁.le
  · rw [bridgePrefixWeight, if_neg he]
    exact (mul_pos hC₁ hC₂).le

private theorem eventually_prefix_fits_of_bounded_position (W : Weights) {K : Set ℝ}
    (hK : IsCompact K) (hPos : K ⊆ Ioi 0) (lam : ℕ → ℝ) (l m d : ℕ → ℕ)
    {b r R : ℝ} (hr : 0 < r) (hR₀ : 0 ≤ R)
    (hLam : ∀ᶠ j in atTop, lam j ∈ K) (hm : Tendsto m atTop atTop)
    (hR : Tendsto (fun j => (m j : ℝ) / ((l j + m j : ℕ) : ℝ)) atTop (𝓝 r))
    (hB : Tendsto (fun j => standardizedEndpoint W (lam j) (l j + m j) (d j)) atTop (𝓝 b)) :
    ∀ᶠ j in atTop, ∀ e : ℕ, |bridgePrefixPosition W (lam j) (l j) (m j) e| ≤ R → e ≤ d j := by
  obtain ⟨v₀, hv₀, hMean⟩ := exists_stepMean_lower W hK hPos
  obtain ⟨a, ha, M, hM, hV⟩ := exists_variance_bounds W hK hPos
  let N (j : ℕ) := l j + m j
  let ρ (j : ℕ) := probeBlockScale W (lam j) (N j)
  let ζ (j : ℕ) := standardizedEndpoint W (lam j) (N j) (d j)
  let B := R + |b| + 1
  let D := r / 2 * v₀
  have hB0 : 0 < B := by dsimp [B]; linarith only [hR₀, abs_nonneg b]
  have hD : 0 < D := mul_pos (half_pos hr) hv₀
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) hm
  have hS := tendsto_sqrt_nat_atTop.comp hN
  have hBound := hB.abs.eventually_lt_const (lt_add_of_pos_right _ zero_lt_one)
  have hx := hR.eventually_const_lt (half_lt_self hr)
  filter_upwards [hLam, hm.eventually_gt_atTop 0, hBound, hx, hS.eventually_ge_atTop (B * Real.sqrt M / D)] with j hj hjm hjB hjR hjS
  intro e he
  let ν := rowVariance ((W.c / W.b) ^ 2) (lam j)
  let v := stepMean W (lam j)
  let q := bridgePrefixPosition W (lam j) (l j) (m j) e
  let s := Real.sqrt (N j : ℝ)
  have hn0 : 0 < N j := hjm.trans_le (Nat.le_add_left _ _)
  have hnR : 0 < (N j : ℝ) := by exact_mod_cast hn0
  have hν : 0 < ν := ha.trans_le (hV _ hj).1
  have hs : 0 < s := Real.sqrt_pos.mpr hnR
  have hρ : 0 < ρ j := mul_pos (Real.sqrt_pos.mpr hν) hs
  have hR₁ : r / 2 ≤ (m j : ℝ) / (N j : ℝ) := hjR.le
  have hM₁ := (le_div_iff₀ hnR).mp hR₁
  have hV₁ : v₀ ≤ v := hMean _ hj
  have hV₂ : D * (N j : ℝ) ≤ (m j : ℝ) * v := by
    have h := mul_le_mul hM₁ hV₁ hv₀.le (Nat.cast_nonneg (α := ℝ) (m j))
    simpa only [D, mul_assoc, mul_comm (N j : ℝ) v₀] using h
  have hRho : ρ j ≤ Real.sqrt M * s :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hV _ hj).2) hs.le
  have hSc : B * ρ j ≤ D * (N j : ℝ) := by
    change B * Real.sqrt M / D ≤ s at hjS
    have hS₁ := (div_le_iff₀ hD).mp hjS
    have hS₂ := mul_le_mul_of_nonneg_right hS₁ hs.le
    have hSq : s ^ 2 = (N j : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    calc
      _ ≤ B * (Real.sqrt M * s) := mul_le_mul_of_nonneg_left hRho hB0.le
      _ = (B * Real.sqrt M) * s := by ring
      _ ≤ _ := by rw [← hSq]; nlinarith only [hS₂]
  have hζ : -(|b| + 1) ≤ ζ j := (abs_le.mp hjB.le).1
  have hQ : q ≤ R := (abs_le.mp he).2
  have hDiff : q - ζ j ≤ B := by dsimp only [B]; linarith only [hQ, hζ]
  have hE : (e : ℝ) - (d j : ℝ) = (q - ζ j) * ρ j - (m j : ℝ) * v := by
    change _ = (((e : ℝ) - (l j : ℝ) * v) / (Real.sqrt ν * s) -
      (((d j : ℝ) - (N j : ℝ) * v) / s) / Real.sqrt ν) * (Real.sqrt ν * s) - (m j : ℝ) * v
    have hs' := hs.ne'
    have hV' := (Real.sqrt_pos.mpr hν).ne'
    field_simp [hs', hV']
    dsimp only [N]
    push_cast
    ring
  have hI : (q - ζ j) * ρ j ≤ (m j : ℝ) * v :=
    (mul_le_mul_of_nonneg_right hDiff hρ.le).trans (hSc.trans hV₂)
  have he' : (e : ℝ) ≤ (d j : ℝ) := by linarith only [hE, hI]
  exact_mod_cast he'

/-- At bounded normalized displacements, the bridge likelihood tends uniformly to the Gaussian likelihood. -/
theorem eventually_bridgePrefixWeight_uniform (W : Weights) {K : Set ℝ}
    (hK : IsCompact K) (hPos : K ⊆ Ioi 0) (lam : ℕ → ℝ) (l m d : ℕ → ℕ)
    {b r R ε : ℝ} (hr : 0 < r) (hR₀ : 0 ≤ R) (hε : 0 < ε)
    (hLam : ∀ᶠ j in atTop, lam j ∈ K) (hm : Tendsto m atTop atTop)
    (hR : Tendsto (fun j => (m j : ℝ) / ((l j + m j : ℕ) : ℝ)) atTop (𝓝 r))
    (hB : Tendsto (fun j => standardizedEndpoint W (lam j) (l j + m j) (d j)) atTop (𝓝 b)) :
    ∀ᶠ j in atTop, ∀ e : ℕ, |bridgePrefixPosition W (lam j) (l j) (m j) e| ≤ R →
      |bridgePrefixWeight W (lam j) (l j) (m j) (d j) e -
        gaussianBridgeWeight b r (bridgePrefixPosition W (lam j) (l j) (m j) e)| < ε := by
  classical
  let P (j e : ℕ) := bridgePrefixPosition W (lam j) (l j) (m j) e
  let F (j e : ℕ) := bridgePrefixWeight W (lam j) (l j) (m j) (d j) e
  by_contra hFail
  have hFreq : ∃ᶠ j : ℕ in atTop, ∃ e, |P j e| ≤ R ∧ ε ≤ |F j e - gaussianBridgeWeight b r (P j e)| := by
    intro h
    apply hFail
    exact h.mono fun j hj e he => lt_of_not_ge (fun H => hj ⟨e, he, H⟩)
  obtain ⟨u, hu, huE⟩ := exists_seq_forall_of_frequently hFreq
  choose E hP hError using huE
  let Q (j : ℕ) := P (u j) (E j)
  have hQ (j : ℕ) : Q j ∈ Icc (-R) R := abs_le.mp (hP j)
  obtain ⟨x, hx, v, hv, hT⟩ := isCompact_Icc.tendsto_subseq hQ
  let j := u ∘ v
  let e := E ∘ v
  have hj : Tendsto j atTop atTop := hu.comp hv.tendsto_atTop
  have hq : Tendsto (fun k => P (j k) (e k)) atTop (𝓝 x) := hT
  have hFit := (eventually_prefix_fits_of_bounded_position W hK hPos lam l m d hr hR₀ hLam hm hR hB).filter_mono le_rfl
  have hFit' : ∀ᶠ k in atTop, e k ≤ d (j k) := by
    filter_upwards [hj.eventually hFit] with k hk
    exact hk (e k) (hP (v k))
  have hm' := hm.comp hj
  have hB' := hB.comp hj
  have hR' := hR.comp hj
  have hRem : Tendsto (fun k => standardizedEndpoint W (lam (j k)) (m (j k)) (d (j k) - e k)) atTop
      (𝓝 ((b - x) / Real.sqrt r)) := by
    have h := (hB'.sub hq).div hR'.sqrt (Real.sqrt_pos.mpr hr).ne'
    refine h.congr' ?_
    filter_upwards [hFit', hm'.eventually_gt_atTop 0, hj.eventually hLam] with k hk hn hL
    exact (standardizedEndpoint_remaining W (hPos hL) _ _ _ _ hn hk).symm
  have hN : Tendsto (fun k => l (j k) + m (j k)) atTop atTop := tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) hm'
  have hRat := tendsto_endpointMass_ratio W hK hPos (lam ∘ j) (fun k => l (j k) + m (j k))
    (m ∘ j) (d ∘ j) (fun k => d (j k) - e k) hr (hj.eventually hLam) hN hm' hR' hB' hRem
  have hF : Tendsto (fun k => F (j k) (e k)) atTop (𝓝 (gaussianBridgeWeight b r x)) := by
    refine hRat.congr' (hFit'.mono fun k hk => ?_)
    change _ = bridgePrefixWeight W (lam (j k)) (l (j k)) (m (j k)) (d (j k)) (e k)
    rw [bridgePrefixWeight, if_pos hk]
    rfl
  have hG := (continuous_gaussianBridgeWeight b r).continuousAt.tendsto.comp hq
  have hAbs := (hF.sub hG).abs
  rw [sub_self, abs_zero] at hAbs
  obtain ⟨k, hk⟩ := (hAbs.eventually_lt_const hε).exists
  exact (hError (v k)).not_gt hk

end

end SixVertexJams.Probe
