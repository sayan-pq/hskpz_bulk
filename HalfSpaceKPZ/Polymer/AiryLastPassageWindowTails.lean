module

public import HalfSpaceKPZ.Polymer.AiryLastPassageMesh
public import HalfSpaceKPZ.Polymer.AiryBridgeDrivenLaw
public import HalfSpaceKPZ.Polymer.AiryRankedUniformModulus
public import HalfSpaceKPZ.Polymer.BrownianLastPassageSlabTail
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Compact-window estimates for DOV Theorem 6.3 -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

theorem tendsto_dov63Size : Tendsto dov63Size atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

theorem eventually_dov63_log_ge (C : ℝ) : ∀ᶠ k : ℕ in atTop, C ≤ log (dov63Size k) :=
  (tendsto_log_atTop.comp tendsto_dov63Size).eventually_ge_atTop C

theorem measurable_airyBridgeAiryWindow (m k : ℕ) (a : ℝ) (T : ℝ≥0) :
    Measurable (airyBridgeAiryWindow m k a T) := by
  apply Measurable.of_eval
  intro i
  exact (ContinuousMap.continuous_precomp _).measurable.comp (measurable_pi_apply i.val)

@[expose] def dov63WindowOscBad {m k : ℕ} (T : ℝ≥0) (W : ℝ) :
    Set (Fin k → C(Iic ((m+1:ℕ)*T),ℝ)) :=
  {f | ∃ (r : Fin (m+1)) (i : Fin k) (s u : Iic T),
    W < |airyBridgeSplitWindow m k T f r i s-airyBridgeSplitWindow m k T f r i u|}

theorem isOpen_dov63WindowOscBad {m k : ℕ} (T : ℝ≥0) (W : ℝ) :
    IsOpen (dov63WindowOscBad (m := m) (k := k) T W) := by
  let E (r : Fin (m+1)) (i : Fin k) (s u : Iic T) :=
    {f : Fin k → C(Iic ((m+1:ℕ)*T),ℝ) | W < |f i (airyBridgeGridInclusion m T r s)-
      f i (airyBridgeGridInclusion m T r u)|}
  rw [show dov63WindowOscBad (m := m) (k := k) T W = ⋃ r, ⋃ i, ⋃ s, ⋃ u, E r i s u by
    ext f
    simp only [dov63WindowOscBad,E,mem_ofPred_eq,mem_iUnion,airyBridgeSplitWindow,ContinuousMap.comp_apply]]
  exact isOpen_iUnion fun r ↦ isOpen_iUnion fun i ↦ isOpen_iUnion fun s ↦ isOpen_iUnion fun u ↦
    isOpen_lt continuous_const (((continuous_apply i).eval_const _).sub ((continuous_apply i).eval_const _)).abs

theorem measurableSet_dov63WindowOscBad {m k : ℕ} (T : ℝ≥0) (W : ℝ) :
    MeasurableSet (dov63WindowOscBad (m := m) (k := k) T W) := by
  let : CompactSpace (Iic ((m+1:ℕ)*T)) := isCompact_iff_compactSpace.mp (by
    simpa only [Icc_bot] using (isCompact_Icc (a := (⊥:ℝ≥0)) (b := (m+1:ℕ)*T)))
  exact (isOpen_dov63WindowOscBad T W).measurableSet

theorem dvCriticalModulus_le_dov63Mesh (k : ℕ) (hL : 1 ≤ log (dov63Size k))
    {r : ℝ} (hr : 0 ≤ r) (hrT : r ≤ (dov63Mesh k:ℝ)) :
    dvCriticalModulus r ≤ 2*sqrt (dov63Mesh k:ℝ)*log (dov63Size k) := by
  let T := (dov63Mesh k:ℝ)
  let K := dov63Size k
  have hT : 0 < T := NNReal.coe_pos.mpr (dov63Mesh_pos k)
  have hT₁ : T ≤ 1 := dov63Mesh_le_one k
  have hK := zero_lt_one.trans_le (dov63Size_one_le k)
  rcases hr.eq_or_lt with he|hp
  · rw [← he]; simp only [dvCriticalModulus,zero_mul,sqrt_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _)) (zero_le_one.trans hL)
  have hg : dvCriticalModulus r ≤ airyWindowModulus 1 r := by
    unfold dvCriticalModulus airyWindowModulus
    apply sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ hr
    rw [show 1+1/r = (1+r)/r by field_simp; ring,log_div (by positivity) hp.ne',
      log_div one_ne_zero hp.ne',log_one]
    linarith only [log_le_sub_one_of_pos (show 0 < 1+r by positivity),hrT,hT₁]
  refine hg.trans ((airyWindowModulus_mono hr hrT hT₁).trans ?_)
  have hlogT : log T = -(6/7:ℝ)*log K := log_rpow hK _
  have hs : 1+(6/7:ℝ)*log K ≤ (2*log K)^2 := by
    nlinarith only [hL,mul_nonneg (sub_nonneg.mpr hL) (add_nonneg (zero_le_one.trans hL) zero_le_one)]
  unfold airyWindowModulus
  change sqrt (T*(1+log (1/T))) ≤ _
  rw [log_div one_ne_zero hT.ne',log_one,zero_sub,hlogT,neg_mul,neg_neg,sqrt_mul hT.le]
  have hb := sqrt_le_sqrt hs
  rw [sqrt_sq (mul_nonneg (by norm_num) (zero_le_one.trans hL) : 0 ≤ 2*log K)] at hb
  linarith only [mul_le_mul_of_nonneg_left hb (sqrt_nonneg T)]

theorem eventually_dov63_airyWindowOsc {x : ℝ} (hx : 0 < x) :
    ∃ D : ℕ, ∀ᶠ k : ℕ in atTop,
    (parabolicAiryRankedPathLaw.map (airyBridgeAiryWindow (dov63Slabs x k) (k+1) 0 (dov63Mesh k)))
      (dov63WindowOscBad (dov63Mesh k) (dov63AirySlabBound D k)) ≤
        ENNReal.ofReal (4*dov63Size k^(-3:ℝ)) := by
  obtain ⟨D,_,h⟩ := exists_airyRanked_criticalModulus_uniform_eventually_le
  refine ⟨D,?_⟩
  have hU := (tendsto_add_atTop_nat 1).eventually (h (x+2) (by linarith))
  filter_upwards [hU,eventually_dov63_log_ge 1] with k hk hL
  let m := dov63Slabs x k
  let T := dov63Mesh k
  let K := dov63Size k
  let F := airyBridgeAiryWindow m (k+1) 0 T
  let U (i : Fin (k+1)) := airyRankedModulusBad i.val (x+2) ((log K)^D)
  let W := dov63AirySlabBound D k
  rw [Measure.map_apply (measurable_airyBridgeAiryWindow _ _ _ _) (measurableSet_dov63WindowOscBad _ _)]
  have hIncl : F ⁻¹' dov63WindowOscBad T W ⊆ ⋃ i, U i := by
    rintro f ⟨r,i,s,u,hBad⟩
    have hCoord (v : Iic T) : ((airyBridgeGridInclusion m T r v).val:ℝ) ∈ Icc 0 (x+2) := by
      refine ⟨NNReal.coe_nonneg _,?_⟩
      exact (NNReal.coe_le_coe.mpr (airyBridgeGridInclusion m T r v).property).trans (dov63Slabs_window k hx.le).2
    let s' := ((airyBridgeGridInclusion m T r s).val:ℝ)
    let u' := ((airyBridgeGridInclusion m T r u).val:ℝ)
    have hDiff : dist s' u' ≤ (T:ℝ) := by
      change dist (((r.val:ℕ):ℝ)*(T:ℝ)+(s.val:ℝ)) (((r.val:ℕ):ℝ)*(T:ℝ)+(u.val:ℝ)) ≤ _
      rw [Real.dist_eq,add_sub_add_left_eq_sub,abs_le]
      have hs := NNReal.coe_le_coe.mpr s.property
      have hu := NNReal.coe_le_coe.mpr u.property
      constructor <;> linarith only [hs,hu,NNReal.coe_nonneg s.val,NNReal.coe_nonneg u.val]
    refine mem_iUnion.mpr ⟨i,s',hCoord s,u',hCoord u,?_⟩
    rw [Real.dist_eq (f i.val s') (f i.val u')]
    have hBound := mul_le_mul_of_nonneg_left (dvCriticalModulus_le_dov63Mesh k hL dist_nonneg hDiff)
      (pow_nonneg (zero_le_one.trans hL) D)
    have hW : (log K)^D* (2*sqrt (T:ℝ)*log K) = W := by dsimp [W,dov63AirySlabBound,T,K]; rw [pow_succ]; ring
    rw [hW] at hBound
    exact hBound.trans_lt (by simpa only [airyBridgeSplitWindow,F,airyBridgeAiryWindow,
      ContinuousMap.comp_apply,ContinuousMap.coe_mk,zero_add] using hBad)
  refine (measure_mono hIncl).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  calc
    _ ≤ ∑ _ : Fin (k+1), ENNReal.ofReal (4*K^(-4:ℝ)) :=
      Finset.sum_le_sum fun i _ ↦ hk i.val i.isLt
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      change K*(4*K^(-4:ℝ)) = 4*K^(-3:ℝ)
      rw [show K*(4*K^(-4:ℝ)) = 4*(K*K^(-4:ℝ)) by ring]
      nth_rw 1 [← rpow_one K]
      rw [← rpow_add (zero_lt_one.trans_le (dov63Size_one_le k))]
      norm_num [K,dov63Size]

theorem eventually_dov63_windowTV {x : ℝ} (hx : 0 < x) :
    ∀ᶠ k : ℕ in atTop,
    let T := dov63Mesh k
    let m := dov63Slabs x k
    let δ := dov63Separation k
    let hK : k+1 ≤ (2*k+1)+1 := by omega
    etvDist ((airyBridgeDrivenLaw (2*k+1) (m+1) (dov63Mesh_pos k) 0 δ).map
      (airyBridgeDrivenWindow hK T δ))
      (parabolicAiryRankedPathLaw.map (airyBridgeAiryWindow m (k+1) 0 T)) ≤
        ENNReal.ofReal (dov63Size k^(-4:ℝ)) := by
  obtain ⟨c,d,hc,hd,h⟩ := airyBridge_theorem_7_2_continuous
  have hratio := (isLittleO_log_id_atTop.comp_tendsto (tendsto_log_atTop.comp tendsto_dov63Size)).bound
    (show 0 < (4/21:ℝ)/c by positivity)
  have hp := ((isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : 0 < (1/63:ℝ))).comp_tendsto
    tendsto_dov63Size).bound (show (0:ℝ) < 1 by norm_num)
  have htail := (tendsto_add_atTop_nat 1).eventually
    (eventually_dov63_polyLog_tail (C := x+2) (show 0 < d*(4/21:ℝ) by positivity))
  filter_upwards [hratio,hp,htail,eventually_dov63_log_ge 1,eventually_ge_atTop (2:ℕ)] with k hR hp hTail hL hk
  intro T m δ hK
  let K := dov63Size k
  have hlog : 0 < log K := zero_lt_one.trans_le hL
  have hγ : c*log (log K)/log K ≤ (4/21:ℝ) := by
    apply (div_le_iff₀ hlog).mpr
    change ‖log (log K)‖ ≤ (4/21:ℝ)/c * ‖log K‖ at hR
    have he : |log (log K)| ≤ (4/21:ℝ)/c * log K := by
      simpa only [Real.norm_eq_abs,abs_of_pos hlog] using hR
    have := mul_le_mul_of_nonneg_left ((le_abs_self (log (log K))).trans he) hc.le
    rwa [← mul_assoc,mul_div_cancel₀ _ hc.ne'] at this
  have hScale : (log K)^2 ≤ K^(1/63:ℝ) := by
    simpa only [Function.comp_apply,Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg (k+1)) _),one_mul] using hp
  rw [map_airyBridgeDrivenLaw_window]
  refine (h (k := k+1) (m := m) (by omega) (by omega) 0 (4/21) hγ (by norm_num) (dov63Mesh_pos k) ?_).trans ?_
  · change K^(-(6/7):ℝ) ≤ K^(-(2/3:ℝ)-4/21)
    norm_num
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hM : K^(6/7:ℝ) ≤ K^2 := by rw [← Real.rpow_natCast]; exact rpow_le_rpow_of_exponent_le (dov63Size_one_le k) (by norm_num)
  have he : exp (-d*(4/21:ℝ)*K^(1/63:ℝ)) ≤ exp (-(d*(4/21:ℝ))*(log K)^2) :=
    exp_le_exp.mpr (by
      rw [neg_mul]
      exact mul_le_mul_of_nonpos_left hScale (neg_nonpos.mpr (by positivity)))
  have hM' := (dov63Slabs_le k hx.le).trans (mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ x+2))
  have ht : (x+2)*K^2*exp (-(d*(4/21:ℝ))*(log K)^2) ≤ K^(-4:ℝ) := hTail
  calc
    _ = ((m+1:ℕ):ℝ)*exp (-d*(4/21:ℝ)*K^(1/63:ℝ)) := by
      rw [show (4/21:ℝ)/12 = 1/63 by norm_num]
    _ ≤ _ := (mul_le_mul hM' he (exp_nonneg _) (by positivity)).trans ht

theorem eventually_dov63_countTail {x : ℝ} (hx : 0 < x) :
    ∀ᶠ k : ℕ in atTop,
      airyBridgeAiryExteriorLaw (2*k+1) (dov63Slabs x k+1) 0 (dov63Mesh k)
        (dov63BoxCountBad k (dov63Slabs x k+1) (dov63Separation k) (dov63ActiveLimit k)) ≤
          ENNReal.ofReal (dov63Size k^(-4:ℝ)) := by
  obtain ⟨c,d,hc,hd,h⟩ := exists_dov63BoxCountBad_le
  have ht := (tendsto_add_atTop_nat 1).eventually (eventually_dov63_polyLog_tail (C := (x+2)*c) hd)
  filter_upwards [h,ht] with k hk ht
  let K := dov63Size k
  let m := dov63Slabs x k
  have hK := dov63Size_one_le k
  change airyBridgeAiryExteriorLaw _ (m+1) 0 _ _ ≤ _
  have hSub : dov63BoxCountBad k (m+1) (dov63Separation k) (dov63ActiveLimit k) ⊆
      dov63BoxCountBad k (m+1) (dov63Separation k) (2*(log K)^2) := by
    rintro z ⟨a,r,ha⟩
    exact ⟨a,r,(Nat.le_ceil _).trans_lt ha⟩
  refine (measure_mono hSub).trans ((hk (m+1) 0 (dov63Mesh k)).trans ?_)
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_mul]
  apply ENNReal.ofReal_le_ofReal
  have hM : K^(6/7:ℝ) ≤ K := by nth_rw 2 [← rpow_one K]; exact rpow_le_rpow_of_exponent_le hK (by norm_num)
  have hM' := (dov63Slabs_le k hx.le).trans (mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ x+2))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM' (zero_le_one.trans hK))
    (mul_nonneg hc.le (exp_nonneg _))).trans ?_
  convert ht using 1
  ring

@[expose] def dov63BrownianSlabBad (x : ℝ) (k : ℕ) : Set (ℕ → C(ℝ≥0,ℝ)) :=
  ⋃ (r : Fin (dov63Slabs x k+1)) (i : Fin (k+1)),
    {p | ∃ s ≤ dov63Mesh k, dov63DriverSlabBound k <
      |p i.val (airyBridgeGridTime _ (dov63Mesh k) r.castSucc+s)-
        p i.val (airyBridgeGridTime _ (dov63Mesh k) r.castSucc)|}

theorem isOpen_dov63BrownianSlabBad (x : ℝ) (k : ℕ) : IsOpen (dov63BrownianSlabBad x k) :=
  isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_brownianDriverSlabBad _ _ _ _

theorem eventually_dov63_driverSlabTail {x : ℝ} (hx : 0 < x) :
    ∀ᶠ k : ℕ in atTop, brownianMelonDriverLaw (dov63BrownianSlabBad x k) ≤
      ENNReal.ofReal (dov63Size k^(-4:ℝ)) := by
  have hTail := (tendsto_add_atTop_nat 1).eventually
    (eventually_dov63_polyLog_tail (C := (x+2)*4) (by norm_num : 0 < (1/4:ℝ)))
  filter_upwards [hTail,eventually_dov63_log_ge 1] with k hTail hL
  let m := dov63Slabs x k
  let T := dov63Mesh k
  let K := dov63Size k
  let W := dov63DriverSlabBound k
  have hT := NNReal.coe_pos.mpr (dov63Mesh_pos k)
  have hW : 0 < W := mul_pos (sqrt_pos.mpr hT) (zero_lt_one.trans_le hL)
  have he : -W^2/(4*(T:ℝ)) = -(1/4:ℝ)*(log K)^2 := by
    dsimp only [W,dov63DriverSlabBound,T,K]
    rw [mul_pow,sq_sqrt hT.le]
    field_simp
  unfold dov63BrownianSlabBad
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (m+1), ∑ _ : Fin (k+1), 4*ENNReal.ofReal (exp (-(1/4:ℝ)*(log K)^2)) :=
      Finset.sum_le_sum fun r _ ↦ (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [← he]
        exact measure_brownianDriverSlabBad_le i.val _ (dov63Mesh_pos k) hW)
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have hM : K^(6/7:ℝ) ≤ K := by nth_rw 2 [← rpow_one K]; exact rpow_le_rpow_of_exponent_le (dov63Size_one_le k) (by norm_num)
      refine mul_le_mul_of_nonneg_right
        ((dov63Slabs_le k hx.le).trans (mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ x+2)))
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (exp_nonneg _))) |>.trans ?_
      convert hTail using 1
      ring

end HalfSpaceKPZ.Polymer
