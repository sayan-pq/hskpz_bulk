module

public import HalfSpaceKPZ.Polymer.KPZRankedClusterTopAsymptotics
public import HalfSpaceKPZ.Probability.BrownianHardMutualOrderMidpoint

/-! # Lower-wall clearance in expanding hard Gibbs windows -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology BigOperators

namespace HalfSpaceKPZ.Polymer

private abbrev Paths := ℕ → C(ℝ,ℝ)
private def radius (n : ℕ) : ℝ≥0 := (n:ℝ≥0)+1
private theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity
private theorem length_pos (n : ℕ) : 0 < 2*radius n := mul_pos two_pos (radius_pos n)

private theorem gaussianVectorMean_le_of_forall_le (m : ℕ) (x : Fin (m+1) → ℝ) {u : ℝ}
    (hu : ∀ i, x i ≤ u) : gaussianVectorMean m x ≤ u := by
  have hN : 0 < (m:ℝ)+1 := by positivity
  unfold gaussianVectorMean
  apply (div_le_iff₀ hN).2
  calc
    _ ≤ ∑ _ : Fin (m+1), u := Finset.sum_le_sum fun i _ ↦ hu i
    _ = _ := by simp [mul_comm]

/-- The probability of clearing the actual next curve at the midpoint
under mutual order alone, on the window of radius `n+1` about zero. -/
def kpzOrderOnlyReferenceMidpointClearance (f : ℕ → C(ℝ,ℝ)) (m n : ℕ) : ℝ≥0∞ :=
  brownianMutualOrderCompactKernel m (√2) (length_pos n)
    ((fun i ↦ f i.val (-(radius n:ℝ))),(fun i ↦ f i.val (radius n:ℝ)))
    (brownianBlockAllMidpointAbove m (length_pos n) (f (m+1) 0))

/-- The true hard redraw at the same pins clears the midpoint of the
actual lower wall with probability one at every radius and depth. -/
theorem kpzHardWallReference_midpointClearance_eq_one (f : ℕ → C(ℝ,ℝ))
    (hOrder : ∀ x : ℝ, StrictAnti (fun k : ℕ ↦ f k x)) (m n : ℕ) :
    let r : ℝ≥0 := (n:ℝ≥0)+1
    let hT : 0 < 2*r := mul_pos two_pos (by positivity)
    let a : BrownianBridgeEndpointPair (m+1) :=
      ((fun i ↦ f i.val (-(r:ℝ))), (fun i ↦ f i.val (r:ℝ)))
    let b : C(Iic (2*r),ℝ) := ⟨fun u ↦ f (m+1) (-(r:ℝ)+u.val),by fun_prop⟩
    brownianHardNearestLowerCompactKernel m (√2) hT (a,b)
      (brownianBlockAllMidpointAbove m hT (f (m+1) 0)) = 1 := by
  intro r hT a b
  have hA : StrictAnti a.1 := fun _ _ hij ↦ hOrder _ (Fin.val_strictMono hij)
  have hB : StrictAnti a.2 := fun _ _ hij ↦ hOrder _ (Fin.val_strictMono hij)
  have hEnd (u : ℝ≥0) (hu : u ≤ 2*r) :
      b ⟨u,hu⟩ = f (m+1) (-(r:ℝ)+(u:ℝ)) := rfl
  have h₀ : b ⟨0,mem_Iic.mpr zero_le⟩ < a.1 (Fin.last m) := by
    rw [hEnd,NNReal.coe_zero,add_zero]
    exact hOrder _ (Nat.lt_succ_self _)
  have h₁ : b ⟨2*r,le_rfl⟩ < a.2 (Fin.last m) := by
    change f (m+1) (-(r:ℝ)+((2*r:ℝ≥0):ℝ)) < f m (r:ℝ)
    have h : -(r:ℝ)+((2*r:ℝ≥0):ℝ) = (r:ℝ) := by push_cast; ring
    rw [h]
    exact hOrder _ (Nat.lt_succ_self _)
  have hMid : b ⟨(2*r)/2,(div_lt_self hT (by norm_num)).le⟩ = f (m+1) 0 := by
    rw [hEnd]
    have h : (((2*r)/2:ℝ≥0):ℝ) = (r:ℝ) := by push_cast; ring
    rw [h,neg_add_cancel]
  have h := brownianHardNearestLowerCompactKernel_midpointAbove_wall_eq_one m (by positivity : 0 < √(2:ℝ))
    hT (a,b) hA hB h₀ h₁
  change brownianHardNearestLowerCompactKernel m (√2) hT (a,b)
    (brownianBlockAllMidpointAbove m hT (b ⟨(2*r)/2,(div_lt_self hT (by norm_num)).le⟩)) = 1 at h
  rwa [hMid] at h

/-- Even if the depth varies, the order-only bridge misses the midpoint
lower wall when distant pins are quadratic and the wall has not descended
to their quadratic scale. -/
theorem tendsto_kpzOrderOnlyReferenceMidpointClearance_of_parabolic_gap
    (f : ℕ → C(ℝ,ℝ)) (m : ℕ → ℕ)
    (hOrder : ∀ x : ℝ, StrictAnti (fun k : ℕ ↦ f k x))
    (hTop : ∀ᶠ n : ℕ in atTop,
      f 0 (-((n:ℝ)+1)) ≤ -((n:ℝ)+1)^2/2 ∧ f 0 ((n:ℝ)+1) ≤ -((n:ℝ)+1)^2/2)
    (hFloor : ∀ᶠ n : ℕ in atTop, -((n:ℝ)+1)^2/4 ≤ f (m n+1) 0) :
    Tendsto (fun n ↦ kpzOrderOnlyReferenceMidpointClearance f (m n) n) atTop (𝓝 0) := by
  have hRef : ∀ᶠ n : ℕ in atTop, kpzOrderOnlyReferenceMidpointClearance f (m n) n ≤
      ENNReal.ofReal (256*gaussianFourthMoment/((n:ℝ)+1)^6) := by
    filter_upwards [hTop,hFloor] with n hn hw
    let r := radius n
    let p : BrownianBridgeEndpointPair (m n+1) :=
      ((fun i ↦ f i.val (-(r:ℝ))), (fun i ↦ f i.val (r:ℝ)))
    have hr : (r:ℝ) = (n:ℝ)+1 := by simp [r,radius]
    have hL : gaussianVectorMean (m n) p.1 ≤ -(r:ℝ)^2/2 := by
      apply gaussianVectorMean_le_of_forall_le
      intro i
      exact ((hOrder (-(r:ℝ))).antitone (Nat.zero_le i.val)).trans (by rw [hr]; exact hn.1)
    have hR : gaussianVectorMean (m n) p.2 ≤ -(r:ℝ)^2/2 := by
      apply gaussianVectorMean_le_of_forall_le
      intro i
      exact ((hOrder (r:ℝ)).antitone (Nat.zero_le i.val)).trans (by rw [hr]; exact hn.2)
    have hGap : (r:ℝ)^2/4 ≤ f (m n+1) 0-
        (gaussianVectorMean (m n) p.1+gaussianVectorMean (m n) p.2)/2 := by
      rw [← hr] at hw
      linarith only [hL,hR,hw]
    refine (brownianMutualOrderCompactKernel_midpointAbove_le_parabolic_gap (m n)
      (radius_pos n) (length_pos n) p (fun _ _ hij ↦ hOrder _ (Fin.val_strictMono hij))
      (fun _ _ hij ↦ hOrder _ (Fin.val_strictMono hij)) _ hGap).trans ?_
    rw [hr]
    apply ENNReal.ofReal_le_ofReal
    have hM : 1 ≤ ((m n:ℝ)+1)^2 := by
      have h : (1:ℝ) ≤ (m n:ℝ)+1 := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le (m n)))
      simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 2
    gcongr
    · exact mul_nonneg (by norm_num) gaussianFourthMoment_nonneg
    · exact le_mul_of_one_le_left (by positivity) hM
  have hN : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hZero : Tendsto (fun n : ℕ ↦ 256*gaussianFourthMoment/((n:ℝ)+1)^6) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (6:ℕ) ≠ 0)).comp hN)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [Function.comp_def,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hZero)
    (Eventually.of_forall fun _ ↦ bot_le) hRef

/-- For every fixed depth the mutual-order reference at actual cluster
pins misses the midpoint lower wall in the expanding-window limit. -/
theorem ae_tendsto_oyLargeDurationRankedCluster_orderOnlyReferenceMidpointClearance
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ))
    (hOrder : ∀ᵐ f ∂μ.toMeasure, ∀ x : ℝ, StrictAnti (fun k : ℕ ↦ f k x)) :
    ∀ᵐ f ∂μ.toMeasure, ∀ m, Tendsto (kpzOrderOnlyReferenceMidpointClearance f m) atTop (𝓝 0) := by
  filter_upwards [hOrder,ae_oyLargeDurationRankedProbabilityLaw_cluster_top_subpower Z mZ τ hτ hScale G hμ] with f hf hg
  intro m
  have h₁ := hg 1 one_pos
  have hN : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hR : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop (atBot ⊔ atTop) := hN.mono_right le_sup_right
  have hL : Tendsto (fun n : ℕ ↦ -((n:ℝ)+1)) atTop (atBot ⊔ atTop) := (tendsto_neg_atTop_atBot.comp hN).mono_right le_sup_left
  have hBig (g : ℕ → ℝ) (hG : Tendsto g atTop (atBot ⊔ atTop))
      (hAbs : ∀ n, |g n| = (n:ℝ)+1) :
      ∀ᶠ n : ℕ in atTop, f 0 (g n) ≤ -((n:ℝ)+1)^2/2 := by
    have hSmall := (h₁.comp hG).eventually_lt_const zero_lt_one
    filter_upwards [hSmall,hN.eventually_ge_atTop (4:ℝ)] with n hn h4
    have hN' : 0 < (n:ℝ)+1 := by positivity
    change (f 0 (g n)+(g n)^2)/(2+|g n|)^(1:ℝ) < 1 at hn
    rw [rpow_one,hAbs] at hn
    have hh : f 0 (g n)+(g n)^2 < 2+((n:ℝ)+1) := by
      simpa only [one_mul] using (div_lt_iff₀ (by positivity)).1 hn
    have hSquare : (g n)^2 = ((n:ℝ)+1)^2 := by rw [← hAbs n,sq_abs]
    nlinarith only [hh,hSquare,mul_nonneg (by linarith : 0 ≤ (n:ℝ)+1-4) hN'.le,h4]
  have hF : ∀ᶠ n : ℕ in atTop, -((n:ℝ)+1)^2/4 ≤ f (m+1) 0 := by
    have hQ := ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hN).eventually_ge_atTop
      (-4*f (m+1) 0)
    filter_upwards [hQ] with n hn
    change -4*f (m+1) 0 ≤ ((n:ℝ)+1)^2 at hn
    linarith only [hn]
  exact tendsto_kpzOrderOnlyReferenceMidpointClearance_of_parabolic_gap f (fun _ ↦ m) hf
    ((hBig _ hL (fun n ↦ by rw [abs_neg,abs_of_nonneg (by positivity)])).and
      (hBig _ hR (fun n ↦ abs_of_nonneg (by positivity)))) hF

end HalfSpaceKPZ.Polymer
