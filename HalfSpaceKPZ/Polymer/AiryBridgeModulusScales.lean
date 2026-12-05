module

public import HalfSpaceKPZ.Polymer.AiryBridgeDVScales
public import HalfSpaceKPZ.Polymer.AiryBridgeModulusJoining

/-! # Rank and mesh scales in the proof of DV Theorem 8.1 -/

noncomputable section
public section

open Filter Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- A fixed logarithmic power produces the admissible bridge mesh and
expresses its square-root scale exactly. -/
theorem eventually_dv_modulus_scales (q : ℕ) (hq : 4 ≤ q) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ k : ℕ in atTop,
      let K := (k:ℝ)
      let A := (log K)^q
      let γ := 12*(q:ℝ)*log (log K)/log K
      let T := K^(-(2/3:ℝ)-γ)
      let m := ⌈t/T⌉₊
      3 ≤ k ∧ 1 ≤ log K ∧ 0 ≤ γ ∧ γ ≤ 1/3 ∧ 0 < T ∧ T ≤ 1 ∧
      t ≤ ((m+1:ℕ):ℝ)*T ∧ ((m+1:ℕ):ℝ)*T ≤ t+2 ∧
      ((m+1:ℕ):ℝ) ≤ (t+2)*K ∧
      K^(γ/12) = A ∧ (log K)^2 ≤ A ∧ A ≤ K ∧
      (log K)^2 ≤ γ*A ∧ K^(-(1/3:ℝ))/sqrt T = (log K)^(6*q) := by
  have hLog : Tendsto (fun k : ℕ ↦ log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hRatio : Tendsto (fun x : ℝ ↦ log x/x) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using
      tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hGamma : Tendsto (fun k : ℕ ↦ 12*(q:ℝ)*log (log (k:ℝ))/log (k:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero,mul_div_assoc] using (hRatio.comp hLog).const_mul (12*(q:ℝ))
  filter_upwards [eventually_ge_atTop (3:ℕ), hLog.eventually_ge_atTop (exp 1),
    hGamma.eventually (gt_mem_nhds (show (0:ℝ) < 1/3 by norm_num))] with k hk hLogExp hγ
  dsimp only
  let K : ℝ := k
  let A := (log K)^q
  let γ := 12*(q:ℝ)*log (log K)/log K
  let T := K^(-(2/3:ℝ)-γ)
  let m := ⌈t/T⌉₊
  have hK₁ : 1 ≤ K := by
    change (1:ℝ) ≤ (k:ℝ)
    exact_mod_cast (show 1 ≤ k by omega)
  have hK : 0 < K := zero_lt_one.trans_le hK₁
  have hLL : 1 ≤ log (log K) := by
    rw [← log_exp (1:ℝ)]
    exact log_le_log (exp_pos _) hLogExp
  have hLog₁ : 1 ≤ log K := (by linarith [add_one_le_exp (1:ℝ)] : (1:ℝ) ≤ exp 1).trans hLogExp
  have hLog₀ : 0 < log K := zero_lt_one.trans_le hLog₁
  have hγ₀ : 0 ≤ γ := by unfold γ; positivity
  have hγ₁ : γ ≤ 1/3 := hγ.le
  have hT : 0 < T := rpow_pos_of_pos hK _
  have hT₁ : T ≤ 1 := rpow_le_one_of_one_le_of_nonpos hK₁ (by linarith only [hγ₀])
  have hInv : T⁻¹ ≤ K := by
    unfold T
    rw [← rpow_neg hK.le]
    exact rpow_le_self_of_one_le hK₁ (by linarith only [hγ₁])
  have hAe : K^(γ/12) = A := by
    unfold A
    rw [rpow_def_of_pos hK,show (log K)^q = (exp (log (log K)))^q by rw [exp_log hLog₀],← exp_natCast_mul]
    congr 1
    unfold γ
    field_simp
  have hA : (log K)^2 ≤ A := pow_le_pow_right₀ hLog₁ (by omega)
  have hAK : A ≤ K := hAe ▸ rpow_le_self_of_one_le hK₁ (by linarith only [hγ₁])
  have hScale : (log K)^2 ≤ γ*A := by
    have hq' : (1:ℝ) ≤ 12*(q:ℝ) := by
      have h : (4:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
      linarith only [h]
    have hPow : (log K)^3 ≤ A := pow_le_pow_right₀ hLog₁ (by omega)
    have hBasic : (1:ℝ) ≤ 12*(q:ℝ)*log (log K) := by
      simpa only [one_mul] using mul_le_mul hq' hLL zero_le_one (zero_le_one.trans hq')
    unfold γ
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hLog₀).mpr
    have hLower : A ≤ 12*(q:ℝ)*log (log K)*A := le_mul_of_one_le_left (by positivity) hBasic
    exact (by simpa only [pow_succ] using hPow : (log K)^2*log K ≤ A).trans hLower
  have hSqrt : K^(-(1/3:ℝ))/sqrt T = (log K)^(6*q) := by
    unfold T
    rw [sqrt_eq_rpow,← rpow_mul hK.le,← rpow_sub hK]
    have he : -(1/3:ℝ)-(-(2/3:ℝ)-γ)*(1/2:ℝ) = γ/12*6 := by ring
    rw [he,show (6:ℝ) = (6:ℕ) by norm_num,rpow_mul_natCast hK.le,hAe,← pow_mul]
    congr 1
    omega
  have hLower : t ≤ ((m+1:ℕ):ℝ)*T := by
    have hCeil : t/T ≤ (m:ℝ) := Nat.le_ceil _
    exact ((div_le_iff₀ hT).mp hCeil).trans (by gcongr; omega)
  have hUpper₀ : ((m+1:ℕ):ℝ) ≤ t/T+2 := by
    have hCeil : (m:ℝ) < t/T+1 := Nat.ceil_lt_add_one (by positivity)
    push_cast
    linarith only [hCeil]
  have hUpper : ((m+1:ℕ):ℝ)*T ≤ t+2 := by
    refine (mul_le_mul_of_nonneg_right hUpper₀ hT.le).trans ?_
    rw [add_mul,div_mul_cancel₀ _ hT.ne']
    linarith only [hT₁]
  refine ⟨hk,hLog₁,hγ₀,hγ₁,hT,hT₁,hLower,hUpper,hUpper₀.trans ?_,hAe,hA,hAK,hScale,hSqrt⟩
  rw [div_eq_mul_inv,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hInv ht.le)
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hK₁ (by norm_num : (0:ℝ) ≤ 2))

/-- A squared-logarithm exponential beats the required inverse-square
rank bound even after any fixed quadratic prefactor. -/
theorem eventually_dv_modulus_tail_le {d C : ℝ} (hd : 0 < d) :
    ∀ᶠ k : ℕ in atTop,
      C*(k:ℝ)^2*exp (-d*(log (k:ℝ))^2) ≤ (k:ℝ)^(-2:ℝ) := by
  have hLog : Tendsto (fun k : ℕ ↦ log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_dv_bridge_absorb_poly (C := C) hd,
    hLog.eventually_ge_atTop (4/d),eventually_ge_atTop (1:ℕ)] with k hk hL hk₁
  refine (hk _ le_rfl).trans ?_
  rw [rpow_def_of_pos (Nat.cast_pos.mpr (zero_lt_one.trans_le hk₁))]
  apply exp_le_exp.mpr
  have h : 4 ≤ d*log (k:ℝ) := (div_le_iff₀' hd).mp hL
  have hK : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk₁
  have h' := mul_le_mul_of_nonneg_right h (log_nonneg hK)
  nlinarith only [h']

/-- The window gauge and the gauge in DV (75) differ by a constant that
depends only on the window. -/
theorem exists_airyWindowModulus_le_dv {H : ℝ} (hH : 1 ≤ H) :
    ∃ D > 0, ∀ r ∈ Ioc (0:ℝ) H, airyWindowModulus H r ≤ D*sqrt (r*log (1+1/r)) := by
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  let L := log (1+1/H)
  have hL : 0 < L := log_pos (lt_add_of_pos_right _ (one_div_pos.mpr hH₀))
  let C := (1+log H)/L+1
  have hC : 0 < C := by unfold C; have := log_nonneg hH; positivity
  refine ⟨sqrt C,sqrt_pos.mpr hC,?_⟩
  intro r hr
  have hLog : L ≤ log (1+1/r) := by
    apply log_le_log (by positivity)
    exact add_le_add_right (one_div_le_one_div_of_le hr.1 hr.2) _
  have hAux : -log r ≤ log (1+1/r) := by
    rw [← log_inv]
    exact log_le_log (inv_pos.mpr hr.1) (by rw [one_div]; linarith)
  have h := mul_le_mul_of_nonneg_left hLog (show 0 ≤ (1+log H)/L by
    have := log_nonneg hH
    positivity)
  rw [div_mul_cancel₀ _ hL.ne'] at h
  unfold airyWindowModulus
  rw [← sqrt_mul hC.le,log_div hH₀.ne' hr.1.ne',mul_left_comm]
  apply sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ hr.1.le
  unfold C
  rw [add_mul,one_mul]
  linarith only [h,hAux]

end HalfSpaceKPZ.Polymer
