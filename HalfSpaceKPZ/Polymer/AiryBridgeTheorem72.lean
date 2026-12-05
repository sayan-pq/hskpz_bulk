module

public import HalfSpaceKPZ.Polymer.AiryBridgeRepresentationDV
public import HalfSpaceKPZ.Polymer.AiryBridgeRankLocalization
public import HalfSpaceKPZ.Polymer.AiryBridgeDVScales

/-! # The quantitative bridge representation of DV Theorem 7.2 -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology Nat

namespace HalfSpaceKPZ.Polymer

/-- On an equally spaced grid of mesh `T`, the bridge representation and
the parabolic Airy ensemble restricted to the top ranks have exponentially
close laws. The represented duration is `(m+1)*T`. -/
theorem airyBridge_theorem_7_2 :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ {n m k : ℕ}, 3 ≤ k → ∀ (hn : n+1 = 2*k),
      ∀ (a γ : ℝ), c*log (log (k:ℝ))/log (k:ℝ) ≤ γ → γ ≤ 2 →
      ∀ {T : ℝ≥0} (hT : 0 < T), (T:ℝ) ≤ (k:ℝ)^(-(2/3:ℝ)-γ) →
      let hk : k ≤ n+1 := by omega
      let δ := (k:ℝ)^(-(1/3:ℝ)-γ/4)
      let ν := airyBridgeAiryExteriorLaw n (m+1) a T
      etvDist ((ν ⊗ₘ airyCloseBridgeKernel n (m+1) hT δ).map (airyBridgeTopReadout hk T ∘ Prod.snd))
        (parabolicAiryRankedPathLaw.map (airyBridgeTopReadout hk T ∘ airyBridgeSlabPaths n (m+1) a T)) ≤
        ((m+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (exp (-d*γ*(k:ℝ)^(γ/12))) := by
  obtain ⟨lo,g,hlo,hlo',hg,hGap⟩ := exists_dv_bridge_wall_level
  obtain ⟨dw,hdw,hWall⟩ := exists_airyBridgeAiryExteriorLaw_wallAbove_le hlo hlo'
  obtain ⟨Bw,A₀,ds,Cs,hBw,hA₀,hds,hCs,hSmall⟩ := exists_airyBridgeAiryExteriorLaw_largeComponent_le_dv
  obtain ⟨Bp,dp,Cp,hBp,hdp,hCp,hPins⟩ := exists_airyBridgeAiryExteriorLaw_pinRigidityFailure_le
  let B := max Bw Bp
  have hB : 0 ≤ B := hBw.le.trans (le_max_left _ _)
  let rate := min (min dw ds) (min dp (1/64))
  have hRate : 0 < rate := lt_min (lt_min hdw hds) (lt_min hdp (by norm_num))
  have hRatew : rate ≤ dw := (min_le_left _ _).trans (min_le_left _ _)
  have hRates : rate ≤ ds := (min_le_left _ _).trans (min_le_right _ _)
  have hRatep : rate ≤ dp := (min_le_right _ _).trans (min_le_left _ _)
  have hRateq : rate ≤ 1/64 := (min_le_right _ _).trans (min_le_right _ _)
  let C := 4*(Cs+Cp)+1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let D := 6*C+32
  have hLog : Tendsto (fun k : ℕ ↦ log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨Nw,hNw⟩ := eventually_atTop.mp hWall
  have hEventually : ∀ᶠ k : ℕ in atTop,
      (∀ A : ℝ, (log (k:ℝ))^2 ≤ A → A ≤ (k:ℝ)^(1/6:ℝ) →
        1+A+2*(k:ℝ)^(2/3:ℝ)/A^4 ≤ g*(k:ℝ)^(2/3:ℝ)) ∧
      (∀ A : ℝ, A ≤ (k:ℝ)^(1/6:ℝ) → ∀ n : ℕ, n+1 = 2*k →
        ∃ u : Fin (n+1), k-1+4*⌊A/4⌋₊ ≤ u.val ∧ ((u.val+1:ℕ):ℝ) ≤ (5/4:ℝ)*(k:ℝ)) ∧
      B*log (2*(k:ℝ)+1) ≤ (log (k:ℝ))^2 ∧ A₀ ≤ log (k:ℝ) ∧ Nw ≤ k ∧
      (∀ A : ℝ, (log (k:ℝ))^2 ≤ A → D*(k:ℝ)^2*exp (-rate*A) ≤ exp (-(rate/2)*A)) := by
    filter_upwards [eventually_dv_bridge_anchor_margin hg, eventually_dv_bridge_anchor_rank,
      eventually_dv_bridge_log_rigidity B hB,hLog.eventually_ge_atTop A₀,eventually_ge_atTop Nw,
      eventually_dv_bridge_absorb_poly (C := D) hRate] with k h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hEventually
  obtain ⟨c,hc,hGamma⟩ := exists_dv_bridge_log_scale N
  let d := rate/4
  refine ⟨c,d,hc,by unfold d; positivity,?_⟩
  intro n m k hk hn a γ hγ hγ₂ T hT hMesh hk' δ ν
  let K : ℝ := k
  let A := K^(γ/12)
  let pairs := ⌊A/4⌋₊
  let L : ℝ := (m+1:ℕ)
  let wallLevel := -lo*((n+2:ℕ):ℝ)^(2/3:ℝ)
  have hK : 1 ≤ K := by
    change (1:ℝ) ≤ (k:ℝ)
    exact_mod_cast (show 1 ≤ k by omega)
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hkn : 0 < k := by omega
  have hA : 0 < A := rpow_pos_of_pos hK₀ _
  obtain ⟨hkN,hLogA⟩ := hGamma k hk γ hγ hγ₂
  obtain ⟨hMargin,hAnchorRank,hLogB,hLogA₀,hNwk,hAbsorb⟩ := hN k hkN
  have hLog₁ : 1 ≤ log K := (by linarith only [hA₀] : (1:ℝ) ≤ A₀).trans hLogA₀
  have hLogSq : log K ≤ (log K)^2 := by
    simpa only [pow_one] using pow_le_pow_right₀ hLog₁ (by norm_num : (1:ℕ) ≤ 2)
  have hAbig : A₀ ≤ A := hLogA₀.trans (hLogSq.trans hLogA)
  have hA₁ : 1 ≤ A := le_trans (by linarith only [hA₀]) hAbig
  have hAhi : A ≤ K^(1/6:ℝ) := rpow_le_rpow_of_exponent_le hK (by linarith)
  have hAK : A ≤ K := hAhi.trans (rpow_le_self_of_one_le hK (by norm_num))
  have hγ₀ : 0 ≤ γ := by
    refine le_trans ?_ hγ
    exact div_nonneg (mul_nonneg hc.le (log_nonneg hLog₁)) (zero_le_one.trans hLog₁)
  have hT' : (T:ℝ) ≤ 1 := hMesh.trans (rpow_le_one_of_one_le_of_nonpos hK (by linarith))
  obtain ⟨u,hu,hRank⟩ := hAnchorRank A hAhi n hn
  have hpairs : 0 < pairs := Nat.le_floor (by
    change ((1:ℕ):ℝ) ≤ A/4
    rw [Nat.cast_one]
    linarith only [hAbig,hA₀])
  have hSpan : ((4*pairs:ℕ):ℝ) ≤ A := by
    have ht := Nat.floor_le (show 0 ≤ A/4 by positivity)
    push_cast
    change 4*(⌊A/4⌋₊:ℝ) ≤ A
    linarith
  let BS := airyBridgeLargeComponentEvent (n := n) (m := m+1) (5*δ) pairs
  let BP := airyBridgePinRigidityFailure (n := n) (m := m+1) a T A
  let BW := airyBridgeWallAbove (n := n) (m := m+1) a T wallLevel
  let bad := (BS ∪ BP) ∪ BW
  have mBad : MeasurableSet bad :=
    ((measurableSet_airyBridgeLargeComponentEvent _ _).union
      (measurableSet_airyBridgePinRigidityFailure _ _ _)).union
      (measurableSet_airyBridgeWallAbove _ _ _)
  have hOffS (z : AiryBridgeExterior n (m+1)) (hz : z ∉ bad) : z ∉ BS :=
    fun h ↦ hz (Or.inl (Or.inl h))
  have hOffP (z : AiryBridgeExterior n (m+1)) (hz : z ∉ bad) : z ∉ BP :=
    fun h ↦ hz (Or.inl (Or.inr h))
  have hOffW (z : AiryBridgeExterior n (m+1)) (hz : z ∉ bad) : z ∉ BW :=
    fun h ↦ hz (Or.inr h)
  have hAnchor (z : AiryBridgeExterior n (m+1)) (hz : z ∉ bad) (t : Fin (m+2)) :
      wallLevel+(T:ℝ)^2+((n+1-u.val:ℕ):ℝ)*(δ/A) ≤ z.1 t u+(a+t.val*(T:ℝ))^2 := by
    have hh := dv_bridge_anchor_inequality (γ := γ) hn hkn u hRank hlo.le hGap hA.le rfl
      (NNReal.coe_nonneg T) hT' (hMargin A hLogA hAhi)
    have hDev := airyBridgePinRigidity_le_of_notMem (hOffP z hz) t u
    have hLoc : ((u.val+1:ℕ):ℝ)^(-(1/3:ℝ)) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ u.val+1 by omega)) (by norm_num)
    have hDev' := hDev.trans (mul_le_of_le_one_right hA.le hLoc)
    exact hh.trans (by linarith only [(abs_le.mp hDev').1])
  let q := (((m+1)*(n+1):ℕ):ℝ≥0∞)*
    (ENNReal.ofReal A*(4*ENNReal.ofReal (exp (-((k:ℝ)^(γ/3))/64))))
  have hCompare := airyBridge_etvDist_airy_le_of_good_exterior hkn hk' a γ hT hMesh pairs hpairs u hu
    hSpan wallLevel mBad hOffS hOffW hAnchor
  have hLogS : Bw*log (2*K+1) ≤ A :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (log_nonneg (by linarith))).trans (hLogB.trans hLogA)
  have hLogP : Bp*log ((n:ℝ)+2) ≤ A := by
    have he : (n:ℝ)+2 = 2*K+1 := by
      have e : (n:ℝ)+1 = 2*(k:ℝ) := by exact_mod_cast hn
      dsimp [K]
      linarith
    rw [he]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (log_nonneg (by linarith))).trans (hLogB.trans hLogA)
  have hBS : ν BS ≤ (((m+2)*(n+1):ℕ):ℝ≥0∞)*ENNReal.ofReal (Cs*exp (-ds*A)) :=
    hSmall (by omega) hn a T γ hγ₂ hAbig hLogS
  have hBP : ν BP ≤ (((m+2)*(n+1):ℕ):ℝ≥0∞)*ENNReal.ofReal (Cp*exp (-dp*A)) :=
    hPins n (m+1) a T A hLogP
  have hBW : ν BW ≤ ((m+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (exp (-dw*((n+2:ℕ):ℝ))) :=
    hNw n (by omega) (m+1) a T hT'
  have hFactor : (((m+2)*(n+1):ℕ):ℝ) ≤ L*4*K := by
    rw [hn]
    dsimp [L,K]
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) k,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) k)]
  have hRew : ((n+2:ℕ):ℝ) ≥ K := by
    change (k:ℝ) ≤ ((n+2:ℕ):ℝ)
    exact Nat.cast_le.mpr (by omega)
  have hBs' : ν BS ≤ ENNReal.ofReal ((L*4*K)*(Cs*exp (-rate*A))) := by
    refine hBS.trans ?_
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    gcongr
  have hBp' : ν BP ≤ ENNReal.ofReal ((L*4*K)*(Cp*exp (-rate*A))) := by
    refine hBP.trans ?_
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    gcongr
  have hBw' : ν BW ≤ ENNReal.ofReal (L*exp (-rate*A)) := by
    refine hBW.trans ?_
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    simpa only [neg_mul] using neg_le_neg (mul_le_mul hRatew (hAK.trans hRew) hA.le hdw.le)
  have hBad : ν bad ≤ ENNReal.ofReal (L*C*K^2*exp (-rate*A)) := by
    refine (measure_union_le _ _).trans ((add_le_add
      ((measure_union_le _ _).trans (add_le_add hBs' hBp')) hBw').trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he : L*4*K*(Cs*exp (-rate*A))+L*4*K*(Cp*exp (-rate*A))+L*exp (-rate*A) =
        L*(4*(Cs+Cp)*K+1)*exp (-rate*A) := by ring
    rw [he,mul_assoc L C]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold C
    have h₁ : K ≤ K^2 := by
      simpa only [pow_one] using pow_le_pow_right₀ hK (by norm_num : (1:ℕ) ≤ 2)
    have h₂ : 1 ≤ K^2 := hK.trans h₁
    rw [add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂
  have hQ : q ≤ ENNReal.ofReal (L*8*K^2*exp (-rate*A)) := by
    have hPower : K^(γ/3) = A^4 := by
      unfold A
      rw [← rpow_mul_natCast hK₀.le]
      congr 1
      push_cast
      ring
    have hD : rate*A ≤ A^4/64 := by
      have h₁ := mul_le_mul_of_nonneg_right hRateq hA.le
      have h₂ : A ≤ A^4 := by simpa only [pow_one] using pow_le_pow_right₀ hA₁ (by decide : (1:ℕ) ≤ 4)
      linarith
    dsimp only [q]
    rw [← ENNReal.ofReal_natCast, show (4:ℝ≥0∞) = ENNReal.ofReal (4:ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hA.le,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    change ((((m+1)*(n+1):ℕ):ℝ)*(A*(4*exp (-K^(γ/3)/64)))) ≤ _
    rw [hn,hPower]
    push_cast
    have he : L*(2*K)*(A*(4*exp (-A^4/64))) = (L*8*K)*A*exp (-A^4/64) := by ring
    have hL : L = (m:ℝ)+1 := by simp [L]
    rw [← hL]
    change L*(2*K)*(A*(4*exp (-A^4/64))) ≤ _
    rw [he,pow_two,← mul_assoc (L*8) K K]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hAK (by positivity))
      (exp_le_exp.mpr (by linarith only [hD])) (by positivity) (by positivity)
  refine hCompare.trans ((add_le_add
    (mul_le_mul_of_nonneg_left hBad zero_le) (mul_le_mul_of_nonneg_left hQ zero_le)).trans ?_)
  rw [show (6:ℝ≥0∞) = ENNReal.ofReal (6:ℝ) by norm_num,
    show (4:ℝ≥0∞) = ENNReal.ofReal (4:ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast (n := m+1),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have he : 6*(L*C*K^2*exp (-rate*A))+4*(L*8*K^2*exp (-rate*A)) = L*(D*K^2*exp (-rate*A)) := by
    unfold D
    ring
  rw [he]
  refine mul_le_mul_of_nonneg_left ((hAbsorb A hLogA).trans (exp_le_exp.mpr ?_)) (by positivity)
  unfold d
  nlinarith only [mul_le_mul_of_nonneg_right hγ₂ (show 0 ≤ (rate/4)*A by positivity)]

end HalfSpaceKPZ.Polymer
