module

public import HalfSpaceKPZ.Polymer.AiryRankedCriticalModulus
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Uniform probability bounds for the first ranks on a compact window -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

theorem eventually_dov63_polyLog_tail {d C : ℝ} (hd : 0 < d) :
    ∀ᶠ k : ℕ in atTop, C*(k:ℝ)^2*exp (-d*(log (k:ℝ))^2) ≤ (k:ℝ)^(-4:ℝ) := by
  have hLog := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_dv_bridge_absorb_poly (C := C) hd,
    hLog.eventually_ge_atTop (8/d),eventually_ge_atTop (1:ℕ)] with k hk hL hk₁
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk₁
  refine (hk _ le_rfl).trans ?_
  rw [rpow_def_of_pos (zero_lt_one.trans_le hk')]
  apply exp_le_exp.mpr
  change 8/d ≤ log (k:ℝ) at hL
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀' hd).mp hL) (log_nonneg hk')
  nlinarith only [h]

/-- A quantitative variant of DV Theorem 8.1, with a common logarithmic
modulus coefficient for all ranks at most the size parameter. For small
ranks the auxiliary bridge representation is sampled at a larger rank. -/
theorem exists_airyRanked_criticalModulus_uniform_eventually_le :
    ∃ D : ℕ, 0 < D ∧ ∀ t > 0, ∀ᶠ k : ℕ in atTop, ∀ i < k,
      parabolicAiryRankedPathLaw (airyRankedModulusBad i t ((log (k:ℝ))^D)) ≤
        ENNReal.ofReal (4*(k:ℝ)^(-4:ℝ)) := by
  obtain ⟨C,hC,hBridge⟩ := exists_orderedBridgeCriticalTail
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
  refine ⟨43*q+2,by omega,?_⟩
  intro t ht
  let H := t+2
  have hH₁ : 1 ≤ H := by dsimp [H]; linarith
  have hH : 0 < H := zero_lt_one.trans_le hH₁
  obtain ⟨G,hG,hGauge⟩ := exists_airyWindowModulus_le_dv hH₁
  let M := 3*(2*H*sqrt H+4+2*C)*G
  have hLog : Tendsto (fun k : ℕ ↦ log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hAux : ∀ᶠ k : ℕ in atTop, (log (k:ℝ))^(36*q) ≤ (k:ℝ) := by
    have h := ((isLittleO_pow_log_id_atTop (n := 36*q)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))).bound (show (0:ℝ) < 1 by norm_num)
    filter_upwards [h,hLog.eventually_ge_atTop (1:ℝ)] with k hk hL
    simpa only [Function.comp_apply,Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hL) _),
      id_eq,Real.norm_of_nonneg (Nat.cast_nonneg _),one_mul] using hk
  filter_upwards [eventually_ge_atTop (3:ℕ),hLog.eventually_ge_atTop (exp 1+4),hAux,
    eventually_dv_bridge_log_rigidity Bw hBw.le,eventually_dv_bridge_log_rigidity Bp hBp.le,
    hLog.eventually_ge_atTop A₀,hLog.eventually_ge_atTop M,
    eventually_dov63_polyLog_tail (C := 4*H*Cw) hdw,
    eventually_dov63_polyLog_tail (C := 4*H*Cp) hdp,
    eventually_dov63_polyLog_tail (C := 8*H) (by norm_num : (0:ℝ) < 1/4),
    eventually_dov63_polyLog_tail (C := H) hd] with k hk hLogE hAux hBwL hBpL hA₀L hML hW hP hB hV
  intro i hi
  let K : ℝ := k
  let A := (log K)^q
  let j := max (i+1) ⌈A^36⌉₊
  let J : ℝ := j
  let γ := 12*log A/log J
  let T₀ := J^(-(2/3:ℝ)-γ)
  let m := ⌈t/T₀⌉₊
  let n := 2*j-1
  have hK : (3:ℝ) ≤ K := by change (3:ℝ) ≤ (k:ℝ); exact_mod_cast hk
  have hK₀ : 0 < K := by linarith
  have hKL : 4 ≤ log K := by linarith only [hLogE,exp_pos (1:ℝ)]
  have hLog₁ : 1 ≤ log K := by linarith
  have hLog₀ : 0 < log K := by linarith
  have hA : (log K)^2 ≤ A := pow_le_pow_right₀ hLog₁ (by omega)
  have hAA : 2 ≤ A := (by nlinarith only [hKL,sq_nonneg (log K-4)] : (2:ℝ) ≤ (log K)^2).trans hA
  have hA₀ : 0 < A := by linarith
  have hA36 : A^36 ≤ K := by unfold A; rw [← pow_mul,mul_comm]; exact hAux
  have hJ₀ : A^36 ≤ J := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hjK : j ≤ k := max_le (Nat.succ_le_of_lt hi) (Nat.ceil_le.mpr hA36)
  have hJK : J ≤ K := Nat.cast_le.mpr hjK
  have hJ : 3 ≤ J := (show (3:ℝ) ≤ A^36 by
    exact (by norm_num : (3:ℝ) ≤ 2^36).trans (pow_le_pow_left₀ (by norm_num) hAA _)).trans hJ₀
  have hJp : 0 < J := by linarith
  have hj : 3 ≤ j := by change (3:ℝ) ≤ (j:ℝ) at hJ; exact_mod_cast hJ
  have hLogJ : 1 < log J := ((lt_log_iff_exp_lt (by norm_num)).mpr exp_one_lt_three).trans_le
    (log_le_log (by norm_num) hJ)
  have hLogJ₀ := zero_lt_one.trans hLogJ
  have hLogAK : log A = (q:ℝ)*log (log K) := by unfold A; rw [log_pow]
  have hLogJbound : 36*log A ≤ log J := by
    have h := log_le_log (pow_pos hA₀ _) hJ₀
    rwa [log_pow,Nat.cast_ofNat] at h
  have hγ₀ : 0 ≤ γ := div_nonneg (mul_nonneg (by norm_num) (log_nonneg (by linarith))) hLogJ₀.le
  have hγ₁ : γ ≤ 1/3 := by
    apply (div_le_iff₀ hLogJ₀).mpr
    linarith only [hLogJbound]
  have hγ₂ : γ ≤ 2 := hγ₁.trans (by norm_num)
  have hΓ : c*log (log J)/log J ≤ γ := by
    apply div_le_div_of_nonneg_right _ hLogJ₀.le
    have h1 := log_le_log hJp hJK
    have h₂ := log_le_log hLogJ₀ h1
    nlinarith only [mul_le_mul_of_nonneg_left h₂ hc.le,
      mul_le_mul_of_nonneg_right hq' (log_nonneg hLog₁),hLogAK]
  have hAe : J^(γ/12) = A := by
    rw [rpow_def_of_pos hJp,show log J*(γ/12) = log A by unfold γ; field_simp,exp_log hA₀]
  have hγA : (log K)^2 ≤ γ*A := by
    have hLL : 1 ≤ log (log K) := by
      rw [← log_exp (1:ℝ)]
      exact log_le_log (exp_pos _) (by linarith only [hLogE])
    have h3 : (log K)^3 ≤ A := pow_le_pow_right₀ hLog₁ (by omega)
    have hlogJ' := log_le_log hJp hJK
    have hlogA : 1 ≤ 12*log A := by
      have hqR : (4:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
      rw [hLogAK]
      nlinarith only [mul_le_mul hqR hLL zero_le_one (by positivity : 0 ≤ (q:ℝ))]
    unfold γ
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hLogJ₀).mpr
    calc
      _ ≤ (log K)^2*log K := mul_le_mul_of_nonneg_left hlogJ' (sq_nonneg _)
      _ ≤ A := by simpa only [pow_succ] using h3
      _ ≤ _ := le_mul_of_one_le_left hA₀.le hlogA
  have hA36' : A ≤ A^36 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ A by linarith) (by norm_num : (1:ℕ) ≤ 36)
  have hAK : A ≤ K := hA36'.trans hA36
  have hT₀ : 0 < T₀ := rpow_pos_of_pos hJp _
  have hT₁ : T₀ ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith only [hγ₀])
  have hInv : T₀⁻¹ ≤ K := by
    unfold T₀
    rw [← rpow_neg hJp.le]
    exact (rpow_le_self_of_one_le (by linarith) (by linarith only [hγ₁])).trans hJK
  have hSqrt : J^(-(1/3:ℝ))/sqrt T₀ = A^6 := by
    unfold T₀
    rw [sqrt_eq_rpow,← rpow_mul hJp.le,← rpow_sub hJp,
      show -(1/3:ℝ)-(-(2/3:ℝ)-γ)*(1/2:ℝ) = (γ/12)*(6:ℕ) by norm_num; ring,
      rpow_mul_natCast hJp.le,hAe]
  have hLb : t ≤ ((m+1:ℕ):ℝ)*T₀ := by
    have h := (div_le_iff₀ hT₀).mp (Nat.le_ceil (t/T₀))
    exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) hT₀.le)
  have hU₀ : ((m+1:ℕ):ℝ) ≤ t/T₀+2 := by
    have h : (m:ℝ) < t/T₀+1 := Nat.ceil_lt_add_one (by positivity)
    push_cast
    linarith only [h]
  have hU : ((m+1:ℕ):ℝ)*T₀ ≤ H := by
    refine (mul_le_mul_of_nonneg_right hU₀ hT₀.le).trans ?_
    rw [add_mul,div_mul_cancel₀ _ hT₀.ne']
    linarith only [hT₁]
  have hL : ((m+1:ℕ):ℝ) ≤ H*K := by
    refine hU₀.trans ?_
    rw [div_eq_mul_inv,show H*K=t*K+2*K by dsimp [H]; ring]
    exact add_le_add (mul_le_mul_of_nonneg_left hInv ht.le) (by linarith)
  have hn : n+1 = 2*j := by dsimp [n]; omega
  have hKn : j ≤ n+1 := by omega
  let z : Fin j := ⟨i, lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_left _ _)⟩
  let T : ℝ≥0 := ⟨T₀,hT₀.le⟩
  have hT : 0 < T := hT₀
  let δ := J^(-(1/3:ℝ)-γ/4)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  let B := 2*C*A*log K
  have hB₀ : 0 ≤ B := by unfold B; positivity
  let pairs := ⌊A/4⌋₊
  let Q := ENNReal.ofReal (8*A*exp (-((log K)^2)/4))
  let V := ((m+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (exp (-d*γ*A))
  let ν := airyBridgeAiryExteriorLaw n (m+1) 0 T
  have hLogS : log (2*J+1) ≤ log (2*K+1) :=
    log_le_log (by positivity) (by linarith only [hJK])
  have hLogN : (n:ℝ)+2 = 2*J+1 := by
    have he : (n:ℝ)+1 = 2*(j:ℝ) := by exact_mod_cast hn
    dsimp [J]; linarith only [he]
  have hTV' : etvDist ((ν ⊗ₘ airyCloseBridgeKernel n (m+1) hT δ).map
        (airyBridgeTopReadout hKn T ∘ Prod.snd))
      (parabolicAiryRankedPathLaw.map (airyBridgeTopReadout hKn T ∘ airyBridgeSlabPaths n (m+1) 0 T)) ≤ V := by
    have h := hTV (m := m) hj hn 0 γ hΓ hγ₂ hT (show (T:ℝ) ≤ J^(-(2/3:ℝ)-γ) from le_rfl)
    dsimp only at h
    rw [hAe] at h
    exact h
  have hComp' : ν (airyBridgeLargeComponentEvent (5*δ) pairs) ≤
      (((m+2)*(n+1):ℕ):ℝ≥0∞)*ENNReal.ofReal (Cw*exp (-dw*A)) := by
    have h := hComp (n := n) (m := m+1) (by omega) hn 0 T γ hγ₂
    dsimp only at h
    rw [hAe] at h
    have hSq : log K ≤ (log K)^2 := by
      simpa only [pow_one] using pow_le_pow_right₀ hLog₁ (by norm_num : (1:ℕ) ≤ 2)
    exact h (hA₀L.trans (hSq.trans hA))
      ((mul_le_mul_of_nonneg_left hLogS hBw.le).trans (hBwL.trans hA))
  have hPin' : ν (airyBridgePinRigidityFailure 0 T A) ≤
      (((m+2)*(n+1):ℕ):ℝ≥0∞)*ENNReal.ofReal (Cp*exp (-dp*A)) := by
    apply hPin n (m+1) 0 T A
    rw [hLogN]
    exact (mul_le_mul_of_nonneg_left hLogS hBp.le).trans (hBpL.trans hA)
  have hCount : (((m+2)*(n+1):ℕ):ℝ) ≤ 4*H*K^2 := by
    have hL₁ : ((m+2:ℕ):ℝ) ≤ 2*((m+1:ℕ):ℝ) := by push_cast; linarith
    have ht' : ((m+2:ℕ):ℝ) ≤ 2*(H*K) := hL₁.trans (mul_le_mul_of_nonneg_left hL (by norm_num))
    rw [Nat.cast_mul,hn,Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ 2*(H*K)*(2*K) := mul_le_mul ht' (mul_le_mul_of_nonneg_left hJK (by norm_num))
        (by positivity) (by positivity)
      _ = _ := by ring
  have hPairs : ((4*pairs:ℕ):ℝ) ≤ A := by
    have h := Nat.floor_le (show 0 ≤ A/4 by positivity)
    push_cast
    change 4*(⌊A/4⌋₊:ℝ) ≤ A
    linarith only [h]
  have hLargeS : log 4 ≤ (log K)^2/4 := by
    have h : (4:ℝ)^2 ≤ (log K)^2 := pow_le_pow_left₀ (by norm_num) hKL _
    linarith only [h,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hLocal := measure_airyBridgeAiry_local_modulus_bad_le hKn hT hδ 0 (B*sqrt (T:ℝ)) Q V z
    (fun e he p hp₁ hp₂ j ↦ hBridge hT p hp₁ hp₂ j A (log K)
      ((Nat.cast_le.mpr he).trans hPairs) hLog₀.le hLargeS) hTV'
  have hSlope : A*((i+1:ℕ):ℝ)^(-(1/3:ℝ))/sqrt T₀ ≤ 2*A^43 := by
    let I : ℝ := ((i+1:ℕ):ℝ)
    have hI : 1 ≤ I := Nat.one_le_cast.mpr (Nat.succ_pos i)
    have hI₀ : 0 < I := zero_lt_one.trans_le hI
    have hIJ : I ≤ J := by
      dsimp [I,J,j]
      exact Nat.cast_le.mpr (le_max_left (i+1) ⌈A^(36:ℕ)⌉₊)
    have hJ' : J ≤ max I (A^36+1) := by
      dsimp only [J,j,I]
      rw [Nat.cast_max]
      exact max_le_max le_rfl (Nat.ceil_lt_add_one (pow_nonneg hA₀.le _)).le
    have hDiv : J/I ≤ 2*A^36 := by
      apply (div_le_iff₀ hI₀).mpr
      apply hJ'.trans
      have hA36' := one_le_pow₀ (show 1 ≤ A by linarith) (n := 36)
      have hAI : 1*A^36 ≤ I*A^36 := mul_le_mul_of_nonneg_right hI (pow_nonneg hA₀.le 36)
      have hIA : 1*I ≤ A^36*I := mul_le_mul_of_nonneg_right hA36' hI₀.le
      exact max_le (by nlinarith only [hIA,hI]) (by nlinarith only [hAI,hA36'])
    have hExp : (J/I)^(1/3:ℝ) ≤ 2*A^36 :=
      (rpow_le_self_of_one_le ((le_div_iff₀ hI₀).mpr (by simpa only [one_mul] using hIJ)) (by norm_num)).trans hDiv
    change A*I^(-(1/3:ℝ))/sqrt T₀ ≤ _
    have he : I^(-(1/3:ℝ)) = (J/I)^(1/3:ℝ)*J^(-(1/3:ℝ)) := by
      rw [div_rpow hJp.le hI₀.le,rpow_neg hJp.le,rpow_neg hI₀.le]
      have h : J^(1/3:ℝ) ≠ 0 := (rpow_pos_of_pos hJp _).ne'
      field_simp
    rw [he,show A*((J/I)^(1/3:ℝ)*J^(-(1/3:ℝ)))/sqrt T₀ =
      A*(J/I)^(1/3:ℝ)*(J^(-(1/3:ℝ))/sqrt T₀) by ring,hSqrt]
    calc
      _ ≤ A*(2*A^36)*A^6 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hExp hA₀.le) (by positivity)
      _ = _ := by ring
  have hCoeff : 3*(2*H*sqrt H+2*(A*((z.val+1:ℕ):ℝ)^(-(1/3:ℝ)))/sqrt (T:ℝ)+B)*G ≤
      (log K)^(43*q+2) := by
    let R := (log K)^(43*q+1)
    have hR : 1 ≤ R := one_le_pow₀ hLog₁
    have h₁ : 2*H*sqrt H ≤ (2*H*sqrt H)*R := le_mul_of_one_le_right (by positivity) hR
    have h₂ : 2*(A*((z.val+1:ℕ):ℝ)^(-(1/3:ℝ)))/sqrt (T:ℝ) ≤ 4*R := by
      change 2*(A*((i+1:ℕ):ℝ)^(-(1/3:ℝ)))/sqrt T₀ ≤ _
      rw [mul_div_assoc]
      refine (mul_le_mul_of_nonneg_left hSlope (by norm_num : (0:ℝ) ≤ 2)).trans ?_
      rw [show 2*(2*A^43) = 4*(log K)^(q*43) by unfold A; rw [pow_mul]; ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLog₁ (by omega)) (by norm_num)
    have h₃ : B ≤ 2*C*R := by
      unfold B A R
      rw [mul_assoc,pow_succ]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hLog₁ (by omega)) hLog₀.le) (by positivity)
    calc
      _ ≤ 3*((2*H*sqrt H)*R+4*R+2*C*R)*G := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) (by norm_num)) hG.le
      _ = M*R := by unfold M; ring
      _ ≤ log K*R := mul_le_mul_of_nonneg_right hML (by unfold R; positivity)
      _ = _ := by rw [pow_succ,mul_comm]
  have hW' : ν (airyBridgeLargeComponentEvent (5*δ) pairs) ≤ ENNReal.ofReal (K^(-4:ℝ)) := by
    refine hComp'.trans ?_
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have he : exp (-dw*A) ≤ exp (-dw*(log K)^2) :=
      exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hA hdw.le])
    refine (mul_le_mul hCount (mul_le_mul_of_nonneg_left he hCw.le)
      (by positivity) (by positivity)).trans ?_
    convert hW using 1; ring
  have hP' : ν (airyBridgePinRigidityFailure 0 T A) ≤ ENNReal.ofReal (K^(-4:ℝ)) := by
    refine hPin'.trans ?_
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have he : exp (-dp*A) ≤ exp (-dp*(log K)^2) :=
      exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hA hdp.le])
    refine (mul_le_mul hCount (mul_le_mul_of_nonneg_left he hCp.le)
      (by positivity) (by positivity)).trans ?_
    convert hP using 1; ring
  have hB' : ((m+1:ℕ):ℝ≥0∞)*Q ≤ ENNReal.ofReal (K^(-4:ℝ)) := by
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
  have hV' : V ≤ ENNReal.ofReal (K^(-4:ℝ)) := by
    unfold V
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have he : exp (-d*γ*A) ≤ exp (-d*(log K)^2) :=
      exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hγA hd.le])
    refine (mul_le_mul hL he (by positivity) (by positivity)).trans ?_
    refine le_trans ?_ hV
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by nlinarith only [hK,sq_nonneg (K-1)]) hH.le) (exp_nonneg _)
  have hJoin := measure_airyRankedModulusBad_le_of_grid hKn z hT hLb hU hA₀.le hB₀ hG.le hGauge hCoeff
  refine hJoin.trans ((add_le_add hP' (hLocal.trans (add_le_add (add_le_add hW' hB') hV'))).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp [K]
  ring_nf
  exact le_rfl

end HalfSpaceKPZ.Polymer
