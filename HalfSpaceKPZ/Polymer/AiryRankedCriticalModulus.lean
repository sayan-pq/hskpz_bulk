module

public import HalfSpaceKPZ.Polymer.AiryRankedModulusFromSlabs
public import HalfSpaceKPZ.Polymer.OrderedBridgeCriticalModulus
public import HalfSpaceKPZ.Polymer.AiryRankedFixedModulus
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # DV Theorem 8.1, the critical Airy line modulus -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Quantitative version of the summability in DV (75). -/
theorem exists_airyRanked_criticalModulus_eventually_le {C : ℝ} (hC : 0 < C)
    (hBridge : OrderedBridgeCriticalTail C) :
    ∃ D : ℕ, 0 < D ∧ ∀ t > 0, ∀ᶠ k : ℕ in atTop,
      parabolicAiryRankedPathLaw (airyRankedModulusBad (k-1) t ((log (k:ℝ))^D)) ≤
        ENNReal.ofReal (4*(k:ℝ)^(-2:ℝ)) := by
  obtain ⟨c,d,hc,hd,hTV⟩ := airyBridge_theorem_7_2
  obtain ⟨Bw,A₀,dw,Cw,hBw,hA₀,hdw,hCw,hComp⟩ :=
    exists_airyBridgeAiryExteriorLaw_largeComponent_le_dv
  obtain ⟨Bp,dp,Cp,hBp,hdp,hCp,hPin⟩ :=
    exists_airyBridgeAiryExteriorLaw_pinRigidityFailure_le
  let q := max 4 ⌈c/12⌉₊
  have hq : 4 ≤ q := le_max_left _ _
  have hq' : c ≤ 12*(q:ℝ) := by
    have h₀ : c/12 ≤ (q:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    linarith only [h₀]
  refine ⟨7*q+2,by omega,?_⟩
  intro t ht
  let H := t+2
  have hH₁ : 1 ≤ H := by dsimp [H]; linarith
  have hH : 0 < H := zero_lt_one.trans_le hH₁
  obtain ⟨G,hG,hGauge⟩ := exists_airyWindowModulus_le_dv hH₁
  let M := 3*(2*H*sqrt H+2+2*C)*G
  have hLog : Tendsto (fun k : ℕ ↦ log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_dv_modulus_scales q hq ht,
    eventually_dv_bridge_log_rigidity Bw hBw.le,eventually_dv_bridge_log_rigidity Bp hBp.le,
    hLog.eventually_ge_atTop A₀,hLog.eventually_ge_atTop M,hLog.eventually_ge_atTop 4,
    eventually_dv_modulus_tail_le (C := 4*H*Cw) hdw,
    eventually_dv_modulus_tail_le (C := 4*H*Cp) hdp,
    eventually_dv_modulus_tail_le (C := 8*H) (by norm_num : (0:ℝ) < 1/4),
    eventually_dv_modulus_tail_le (C := H) hd] with k hSc hBwL hBpL hA₀L hML h4 hW hP hB hV
  let K : ℝ := k
  let A := (log K)^q
  let γ := 12*(q:ℝ)*log (log K)/log K
  let T₀ := K^(-(2/3:ℝ)-γ)
  let m := ⌈t/T₀⌉₊
  change 3 ≤ k ∧ 1 ≤ log K ∧ 0 ≤ γ ∧ γ ≤ 1/3 ∧ 0 < T₀ ∧ T₀ ≤ 1 ∧
    t ≤ ((m+1:ℕ):ℝ)*T₀ ∧ ((m+1:ℕ):ℝ)*T₀ ≤ H ∧ ((m+1:ℕ):ℝ) ≤ H*K ∧
    K^(γ/12) = A ∧ (log K)^2 ≤ A ∧ A ≤ K ∧
    (log K)^2 ≤ γ*A ∧ K^(-(1/3:ℝ))/sqrt T₀ = (log K)^(6*q) at hSc
  obtain ⟨hk,hLog₁,hγ₀,hγ₁,hT₀,hT₁,htT,hTH,hL,hAe,hA,hAK,hγA,hSqrt⟩ := hSc
  have hK₁ : 1 ≤ K := by change (1:ℝ) ≤ (k:ℝ); exact_mod_cast (show 1 ≤ k by omega)
  have hK : 0 < K := zero_lt_one.trans_le hK₁
  have hLog₀ : 0 < log K := zero_lt_one.trans_le hLog₁
  have hAA : 0 ≤ A := by unfold A; positivity
  have hLogSq : log K ≤ (log K)^2 := by
    simpa only [pow_one] using pow_le_pow_right₀ hLog₁ (by norm_num : (1:ℕ) ≤ 2)
  let n := 2*k-1
  have hn : n+1 = 2*k := by dsimp [n]; omega
  have hKn : k ≤ n+1 := by omega
  let i : Fin k := ⟨k-1,by omega⟩
  let T : ℝ≥0 := ⟨T₀,hT₀.le⟩
  have hT : 0 < T := hT₀
  let δ := K^(-(1/3:ℝ)-γ/4)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  let B := 2*C*A*log K
  have hB₀ : 0 ≤ B := by unfold B; positivity
  let pairs := ⌊A/4⌋₊
  let Q := ENNReal.ofReal (8*A*exp (-((log K)^2)/4))
  let V := ((m+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (exp (-d*γ*A))
  let ν := airyBridgeAiryExteriorLaw n (m+1) 0 T
  have hγ₂ : γ ≤ 2 := hγ₁.trans (by norm_num)
  have hΓ : c*log (log K)/log K ≤ γ := by
    apply div_le_div_of_nonneg_right _ hLog₀.le
    exact mul_le_mul_of_nonneg_right hq' (log_nonneg hLog₁)
  have hTV' : etvDist ((ν ⊗ₘ airyCloseBridgeKernel n (m+1) hT δ).map
        (airyBridgeTopReadout hKn T ∘ Prod.snd))
      (parabolicAiryRankedPathLaw.map (airyBridgeTopReadout hKn T ∘ airyBridgeSlabPaths n (m+1) 0 T)) ≤ V := by
    have h := hTV (m := m) hk hn 0 γ hΓ hγ₂ hT (show (T:ℝ) ≤ K^(-(2/3:ℝ)-γ) from le_rfl)
    dsimp only at h
    rw [hAe] at h
    exact h
  have hComp' : ν (airyBridgeLargeComponentEvent (5*δ) pairs) ≤
      (((m+2)*(n+1):ℕ):ℝ≥0∞)*ENNReal.ofReal (Cw*exp (-dw*A)) := by
    have h := hComp (n := n) (m := m+1) (by omega) hn 0 T γ hγ₂
    dsimp only at h
    rw [hAe] at h
    exact h (hA₀L.trans (hLogSq.trans hA)) (hBwL.trans hA)
  have hPin' : ν (airyBridgePinRigidityFailure 0 T A) ≤
      (((m+2)*(n+1):ℕ):ℝ≥0∞)*ENNReal.ofReal (Cp*exp (-dp*A)) := by
    have he : (n:ℝ)+2 = 2*K+1 := by
      have h₀ : (n:ℝ)+1 = 2*(k:ℝ) := by exact_mod_cast hn
      dsimp [K]; linarith only [h₀]
    exact hPin n (m+1) 0 T A (by rw [he]; exact hBpL.trans hA)
  have hCount : (((m+2)*(n+1):ℕ):ℝ) ≤ 4*H*K^2 := by
    have hL₁ : ((m+2:ℕ):ℝ) ≤ 2*((m+1:ℕ):ℝ) := by push_cast; linarith
    have ht' : ((m+2:ℕ):ℝ) ≤ 2*(H*K) := hL₁.trans (mul_le_mul_of_nonneg_left hL (by norm_num))
    rw [Nat.cast_mul,hn,Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ 2*(H*K)*(2*K) := mul_le_mul_of_nonneg_right ht' (by positivity)
      _ = _ := by ring
  have hPairs : ((4*pairs:ℕ):ℝ) ≤ A := by
    have h := Nat.floor_le (show 0 ≤ A/4 by positivity)
    push_cast
    change 4*(⌊A/4⌋₊:ℝ) ≤ A
    linarith only [h]
  have hLargeS : log 4 ≤ (log K)^2/4 := by
    have h : (4:ℝ)^2 ≤ (log K)^2 := pow_le_pow_left₀ (by norm_num) h4 _
    linarith only [h,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hLocal := measure_airyBridgeAiry_local_modulus_bad_le hKn hT hδ 0 (B*sqrt (T:ℝ)) Q V i
    (fun e he p hp₁ hp₂ j ↦ hBridge hT p hp₁ hp₂ j A (log K)
      ((Nat.cast_le.mpr he).trans hPairs) hLog₀.le hLargeS) hTV'
  have hBpow : B ≤ 2*C*(log K)^(7*q+1) := by
    change 2*C*A*log K ≤ _
    rw [mul_assoc,pow_succ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hLog₁ (by omega)) hLog₀.le
  have hCoeff : 3*(2*H*sqrt H+2*(A*((i.val+1:ℕ):ℝ)^(-(1/3:ℝ)))/sqrt (T:ℝ)+B)*G ≤
      (log K)^(7*q+2) := by
    have hi : i.val+1 = k := by dsimp [i]; omega
    rw [hi,show (T:ℝ) = T₀ from rfl]
    change 3*(2*H*sqrt H+2*(A*K^(-(1/3:ℝ)))/sqrt T₀+B)*G ≤ _
    rw [show 2*(A*K^(-(1/3:ℝ)))/sqrt T₀ = 2*(A*(K^(-(1/3:ℝ))/sqrt T₀)) by ring,hSqrt]
    have hPow : A*(log K)^(6*q) = (log K)^(7*q) := by rw [← pow_add]; congr 1; omega
    rw [hPow]
    let R := (log K)^(7*q+1)
    have hR : 1 ≤ R := one_le_pow₀ hLog₁
    have h₁ : 2*H*sqrt H ≤ (2*H*sqrt H)*R := le_mul_of_one_le_right (by positivity) hR
    have h₂ : 2*(log K)^(7*q) ≤ 2*R :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLog₁ (by omega)) (by norm_num)
    calc
      _ ≤ 3*((2*H*sqrt H)*R+2*R+2*C*R)*G := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add h₁ h₂) hBpow) (by norm_num)) hG.le
      _ = M*R := by unfold M; ring
      _ ≤ log K*R := mul_le_mul_of_nonneg_right hML (by unfold R; positivity)
      _ = _ := by rw [pow_succ, mul_comm]
  have hW' : ν (airyBridgeLargeComponentEvent (5*δ) pairs) ≤ ENNReal.ofReal (K^(-2:ℝ)) := by
    refine hComp'.trans ?_
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have he : exp (-dw*A) ≤ exp (-dw*(log K)^2) :=
      exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hA hdw.le])
    refine (mul_le_mul hCount (mul_le_mul_of_nonneg_left he hCw.le)
      (by positivity) (by positivity)).trans ?_
    convert hW using 1; ring
  have hP' : ν (airyBridgePinRigidityFailure 0 T A) ≤ ENNReal.ofReal (K^(-2:ℝ)) := by
    refine hPin'.trans ?_
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have he : exp (-dp*A) ≤ exp (-dp*(log K)^2) :=
      exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hA hdp.le])
    refine (mul_le_mul hCount (mul_le_mul_of_nonneg_left he hCp.le)
      (by positivity) (by positivity)).trans ?_
    convert hP using 1; ring
  have hB' : ((m+1:ℕ):ℝ≥0∞)*Q ≤ ENNReal.ofReal (K^(-2:ℝ)) := by
    unfold Q
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hL
      (mul_le_mul_of_nonneg_left hAK (by norm_num : (0:ℝ) ≤ 8)) (by positivity) (by positivity))
      (exp_nonneg _)).trans ?_
    rw [show H*K*(8*K)*exp (-((log K)^2)/4) =
      8*H*K^2*exp (-(1/4:ℝ)*(log K)^2) by ring]
    exact hB
  have hV' : V ≤ ENNReal.ofReal (K^(-2:ℝ)) := by
    unfold V
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have he : exp (-d*γ*A) ≤ exp (-d*(log K)^2) :=
      exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hγA hd.le])
    refine (mul_le_mul hL he
      (by positivity) (by positivity)).trans ?_
    refine le_trans ?_ hV
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by simpa only [pow_one] using pow_le_pow_right₀ hK₁ (by norm_num : (1:ℕ) ≤ 2)) hH.le) (exp_nonneg _)
  have hJoin := measure_airyRankedModulusBad_le_of_grid hKn i hT htT hTH hAA hB₀ hG.le hGauge hCoeff
  refine hJoin.trans ((add_le_add hP' (hLocal.trans (add_le_add (add_le_add hW' hB') hV'))).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp [K]
  ring_nf
  exact le_rfl

/-- The failure probabilities in DV (75) have finite sum. -/
theorem exists_airyRanked_criticalModulus_tsum_lt_top {C : ℝ} (hC : 0 < C)
    (hBridge : OrderedBridgeCriticalTail C) :
    ∃ D : ℕ, 0 < D ∧ ∀ t > 0,
      (∑' k : ℕ, parabolicAiryRankedPathLaw
        (airyRankedModulusBad (k-1) t ((log (k:ℝ))^D))) < ∞ := by
  obtain ⟨D,hD,hEventually⟩ := exists_airyRanked_criticalModulus_eventually_le hC hBridge
  refine ⟨D,hD,?_⟩
  intro t ht
  let E := fun k : ℕ ↦ airyRankedModulusBad (k-1) t ((log (k:ℝ))^D)
  let μ := parabolicAiryRankedPathLaw
  let b := fun k : ℕ ↦ 4*(k:ℝ)^(-2:ℝ)
  have hb : Summable b := (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ) < -1)).mul_left 4
  have hNonneg (k : ℕ) : 0 ≤ (μ (E k)).toReal := ENNReal.toReal_nonneg
  have hSum : Summable (fun k ↦ (μ (E k)).toReal) := by
    apply hb.of_norm_bounded_eventually_nat
    filter_upwards [hEventually t ht] with k hk
    rw [Real.norm_of_nonneg (hNonneg k)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hk).trans_eq
      (ENNReal.toReal_ofReal (show 0 ≤ 4*(k:ℝ)^(-2:ℝ) by positivity))
  change (∑' k : ℕ, μ (E k)) < ∞
  have he (k : ℕ) : μ (E k) = ENNReal.ofReal ((μ (E k)).toReal) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [tsum_congr he]
  rw [← ENNReal.ofReal_tsum_of_nonneg hNonneg hSum]
  exact ENNReal.ofReal_lt_top

/-- The summable bound in DV (75) for the parabolic Airy lines. -/
theorem airyRanked_theorem_8_1_summable :
    ∃ D : ℕ, 0 < D ∧ ∀ t > 0,
      (∑' k : ℕ, parabolicAiryRankedPathLaw
        (airyRankedModulusBad (k-1) t ((log (k:ℝ))^D))) < ∞ := by
  obtain ⟨C,hC,hBridge⟩ := exists_orderedBridgeCriticalTail
  exact exists_airyRanked_criticalModulus_tsum_lt_top hC hBridge

private theorem ae_airyRanked_criticalModulus_uniform_of_tsum {D : ℕ} {t : ℝ}
    (hSum : (∑' k : ℕ, parabolicAiryRankedPathLaw
      (airyRankedModulusBad (k-1) t ((log (k:ℝ))^D))) < ∞)
    (hFixed : ∀ k : ℕ, ∀ᵐ f ∂parabolicAiryRankedPathLaw,
      ∃ B ≥ 0, f ∉ airyRankedModulusBad k t B) :
    ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∃ B > 0,
      ∀ k : ℕ, f ∉ airyRankedModulusBad k t (B*(log ((max 2 (k+1):ℕ):ℝ))^D) := by
  classical
  filter_upwards [ae_eventually_notMem hSum.ne,ae_all_iff.mpr hFixed] with f hTail hAll
  obtain ⟨N,hN⟩ := eventually_atTop.mp hTail
  choose β hβ hGood using hAll
  let W (k : ℕ) := (log ((max 2 (k+1):ℕ):ℝ))^D
  have hW (k : ℕ) : 0 < W k := by
    unfold W
    apply pow_pos (log_pos ?_)
    have h : (2:ℝ) ≤ ((max 2 (k+1):ℕ):ℝ) := by exact_mod_cast (le_max_left 2 (k+1))
    linarith only [h]
  let B := 1+∑ k ∈ Finset.range (max 2 N), β k/W k
  have hB : 1 ≤ B := by
    refine le_add_of_nonneg_right (Finset.sum_nonneg (fun k _ ↦ ?_))
    exact div_nonneg (hβ k) (hW k).le
  refine ⟨B,zero_lt_one.trans_le hB,?_⟩
  intro k
  change f ∉ airyRankedModulusBad k t (B*W k)
  have hMono {x y : ℝ} (hxy : x ≤ y) (h : f ∉ airyRankedModulusBad k t x) :
      f ∉ airyRankedModulusBad k t y := by
    rintro ⟨s,hs,u,hu,hh⟩
    exact h ⟨s,hs,u,hu,(mul_le_mul_of_nonneg_right hxy (sqrt_nonneg _)).trans_lt hh⟩
  by_cases hk : max 2 N ≤ k+1
  · have h := hN (k+1) ((le_max_right _ _).trans hk)
    have h' : f ∉ airyRankedModulusBad k t (W k) := by
      unfold W
      simpa only [Nat.add_sub_cancel,Nat.max_eq_right ((le_max_left _ _).trans hk)] using h
    exact hMono (le_mul_of_one_le_left (hW k).le hB) h'
  · have hMem : k ∈ Finset.range (max 2 N) := Finset.mem_range.mpr (by omega)
    have hTerm : β k/W k ≤ B := (Finset.single_le_sum (f := fun k ↦ β k/W k)
      (fun i _ ↦ div_nonneg (hβ i) (hW i).le) hMem).trans (le_add_of_nonneg_left zero_le_one)
    exact hMono ((div_le_iff₀ (hW k)).mp hTerm) (hGood k)

/-- DV Theorem 8.1. The rank-wise failure probabilities are summable, and
the rank-weighted modulus is finite almost surely on each compact window.
The logarithmic weight for the first rank is `log 2`. -/
theorem airyRanked_theorem_8_1 :
    ∃ D : ℕ, 0 < D ∧ ∀ t > 0,
      (∑' k : ℕ, parabolicAiryRankedPathLaw
        (airyRankedModulusBad (k-1) t ((log (k:ℝ))^D))) < ∞ ∧
      ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∃ B > 0,
        ∀ (k : ℕ) (s : ℝ), s ∈ Icc (0:ℝ) t → ∀ u ∈ Icc (0:ℝ) t,
          dist (f k s) (f k u) ≤ B*(log ((max 2 (k+1):ℕ):ℝ))^D*dvCriticalModulus (dist s u) := by
  obtain ⟨D,hD,hSum⟩ := airyRanked_theorem_8_1_summable
  refine ⟨D,hD,fun t ht ↦ ⟨hSum t ht,?_⟩⟩
  have hFixed := ae_parabolicAiryRankedPathLaw_fixed_criticalModulus ht
  have h := ae_airyRanked_criticalModulus_uniform_of_tsum (hSum t ht)
    (fun k ↦ hFixed.mono (fun _ hf ↦ hf k))
  filter_upwards [h] with f hf
  obtain ⟨B,hB,hGood⟩ := hf
  exact ⟨B,hB,fun k s hs u hu ↦ le_of_not_gt (fun h ↦ hGood k ⟨s,hs,u,hu,h⟩)⟩

end HalfSpaceKPZ.Polymer
