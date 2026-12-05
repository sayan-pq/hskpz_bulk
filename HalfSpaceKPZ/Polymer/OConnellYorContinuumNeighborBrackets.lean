module

public import HalfSpaceKPZ.Polymer.OConnellYorFixedPinOppositeTailComparison
public import HalfSpaceKPZ.Polymer.OConnellYorFixedPinRankedCoupling
public import HalfSpaceKPZ.Probability.SHEContinuousPositivity

/-! # Neighboring bracket on the actual continuum SHE and its ranked paths -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem oyFixedPinWindowBase_zero (N : ℕ) (t : ℝ) :
    oyFixedPinWindowBase N t 0 = oyFixedPinReferenceBase N t := by
  simp [oyFixedPinWindowBase,oyFixedPinWindowOffset]

private theorem oyFixedPinWindowClock_zero {N : ℕ} (hN : 0 < N) (x : ℝ) :
    oyFixedPinWindowClock N 0 x = x/√(N:ℝ) := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hs := (sqrt_pos.mpr hn).ne'
  simp only [oyFixedPinWindowClock,oyFixedPinWindowOffset,zero_mul,Nat.ceil_zero,Nat.cast_zero,zero_add]
  field_simp [hs]
  rw [sq_sqrt hn.le, mul_comm]

private theorem oyPartition_congr_window (β : ℝ) (f g : ℕ → C(ℝ,ℝ)) (k : ℕ)
    {r v s t : ℝ} (hst : s < t) (hr : r ≤ s) (hv : t ≤ v)
    (h : ∀ j ≤ k, ∀ q ∈ Icc r v, f j q = g j q) :
    oyPartition β f 0 k s t = oyPartition β g 0 k s t := by
  apply oyPartition_eq_of_lineIncrements β _ _ _ _ hst
  intro j hj u hu z hz
  rw [h j (by simpa only [zero_add] using hj.2) _ ⟨hr.trans hz.1,hz.2.trans hv⟩,
    h j (by simpa only [zero_add] using hj.2) _ ⟨hr.trans hu.1,hu.2.trans hv⟩]

/-- Read the centered finite ranks on the physical chart of the sheet. -/
@[expose] def oyFixedPinScaledRankedPath (N : ℕ) {t : ℝ} (ht : 0 < t)
    (κ γ c : ℝ) (ω : NoiseTests → ℝ) (j : ℕ) : C(ℝ,ℝ) :=
  ⟨fun x ↦ (oyMovingCenteredRankedPath j (oyFixedPinReferenceCount N t) N ht ω (κ*x)+c)/γ,
    (((oyMovingCenteredRankedPath j (oyFixedPinReferenceCount N t) N ht ω).continuous.comp
      (continuous_const.mul continuous_id)).add continuous_const).div_const _⟩

/-- Finite fixed-pin tests obey the neighboring bracket in the exact
spatial coordinates and deterministic centering of the ranked system. -/
theorem eventually_ae_oyFixedPinScaledRankedPath_neighbor_brackets {t κ γ x : ℝ}
    (ht : 0 < t) (hκ : 0 < κ) (hγ : 0 < γ) (hx : 0 < x) (c : ℝ) (k : ℕ)
    {r₁ r₂ w y z v : ℝ} (hr : r₁ ≤ r₂) (h₁ : r₁ < w) (h₂ : r₂ < y)
    (hwy : w ≤ y) (hyz : y ≤ z) (hzv : z ≤ v) :
    ∀ᶠ N : ℕ in atTop, ∀ᵐ ω ∂whiteNoiseLaw,
      let g := oyFixedPinScaledRankedPath N ht κ γ c ω
      let H (u : ℝ) := log (oyFixedPinWickTest N (oyFixedPinWindowBase N t 0) (oyFixedPinReferenceCount N t)
        (oyFixedPinWindowClock N 0 (κ*x)) (t+oyFixedPinWindowClock N 0 (κ*u)) ω)
      let D (u u' : ℝ) := (H u'-H u)/γ
      let P (r u u' : ℝ) := (log (oyPartition γ g 0 k r u')-log (oyPartition γ g 0 k r u))/γ
      ∀ δ : ℝ, 0 < δ → P r₁ w y ≤ D w y-δ → D z v ≤ P r₂ z v-δ →
        P r₁ y z + log (1-exp (-γ*δ))/γ ≤ D y z ∧
          D y z ≤ P r₂ y z-log (1-exp (-γ*δ))/γ := by
  let τ (N : ℕ) := κ/√(N:ℝ)
  let a (N : ℕ) := if 0 < N then τ N*x else 1
  let n (N : ℕ) := oyFixedPinReferenceCount N t
  let R := max |κ*r₁| |κ*v|
  have hτ : Tendsto τ atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa only [τ,div_eq_mul_inv,mul_zero,Function.comp_apply] using h.const_mul κ
  have ha (N : ℕ) : 0 < a N := by
    by_cases hN : 0 < N
    · simpa only [a,ite_eq_left hN] using mul_pos (div_pos hκ (sqrt_pos.mpr (Nat.cast_pos.mpr hN))) hx
    · simp [a,hN]
  have ha0 : Tendsto a atTop (𝓝 0) := by
    refine (by simpa only [zero_mul] using hτ.mul_const x : Tendsto (fun N ↦ τ N*x) atTop (𝓝 0)).congr' ?_
    exact (eventually_gt_atTop (0:ℕ)).mono fun N hN ↦ (ite_eq_left hN).symm
  have hA : ∀ᶠ N : ℕ in atTop,a N ≤ t/2 := ha0.eventually_le_const (half_pos ht)
  have hNtrend : Tendsto (fun N : ℕ ↦ (n N:ℝ)/N) atTop (𝓝 t) := by
    simpa only [n,oyFixedPinReferenceCount,sub_zero] using (oyDiffusiveCount_scaling (x := 0) (y := 0) ht).2.1
  have hCount := eventually_rank_le_ambient ht hNtrend (k+1)
  have hRank := (eventually_all_finset (Finset.range (k+1))).mpr fun j _ ↦
    eventually_oyFixedPinRankedLines_eq_movingCenteredRankedPath j ht R a ha hA
  have hstart : ∀ᶠ N : ℕ in atTop, τ N*(x-r₁) < t := by
    exact (by simpa only [zero_mul] using hτ.mul_const (x-r₁) :
      Tendsto (fun N ↦ τ N*(x-r₁)) atTop (𝓝 0)).eventually_lt_const ht
  filter_upwards [eventually_gt_atTop (0:ℕ),hRank,hCount,hstart] with N hN hRank hCount hstart
  let l := n N-(k+1)
  let b := oyFixedPinReferenceBase N t
  let d := (N:ℝ)+(oyDiffusiveTemperature N)^2/2
  let u := t-a N
  let s := x-t/τ N
  let p (q : ℝ) := u+τ N*q
  have hτN : 0 < τ N := div_pos hκ (sqrt_pos.mpr (Nat.cast_pos.mpr hN))
  have hL : k+1+l = n N := Nat.add_sub_of_le hCount
  have hpS : p s = 0 := by
    simp only [p,u,s,a,ite_eq_left hN]
    field_simp [hτN.ne']
    ring
  have hs : s < r₁ := by
    rw [show s = x-t/τ N from rfl,sub_lt_comm]
    exact (lt_div_iff₀ hτN).mpr (by rwa [mul_comm])
  have hRead (q : ℝ) : a N+p q = t+oyFixedPinWindowClock N 0 (κ*q) := by
    rw [oyFixedPinWindowClock_zero hN]
    unfold p u τ
    ring
  have hStart : a N+p s = oyFixedPinWindowClock N 0 (κ*x) := by
    rw [hpS,add_zero,oyFixedPinWindowClock_zero hN]
    simp only [a,ite_eq_left hN,τ]
    ring
  let bCenter (j : ℕ) := ((((n N-j:ℕ):ℝ)+1/2)*log N-d*t+c)/γ
  filter_upwards [ae_oyFixedPinWickTest_centered_brackets_of_neighbor_gaps hN b k l (ha N) hτN hγ
    (show 0 ≤ p s by rw [hpS]) hs hr h₁ h₂ hwy hyz hzv bCenter] with ω hω
  let f := oyFixedPinRankedLines N b (k+1+l) (ha N) ω
  let g := lineEnsembleAffineRescale f u (τ N) γ⁻¹ (-d*τ N/γ) bCenter
  let g₀ := oyFixedPinScaledRankedPath N ht κ γ c ω
  have hEq : ∀ j ≤ k, ∀ q ∈ Icc r₁ v, g j q = g₀ j q := by
    intro j hj q hq
    have hq₀ : |κ*q| ≤ R := by
      have hl := mul_le_mul_of_nonneg_left hq.1 hκ.le
      have hu := mul_le_mul_of_nonneg_left hq.2 hκ.le
      exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hl),
        hu.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    have hJ := hRank j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) (κ*q) hq₀ ω
    have hPq : p q = t+(κ*q)/√(N:ℝ)-a N := by unfold p u τ; ring
    dsimp only at hJ
    rw [← hPq] at hJ
    change oyFixedPinRankedLines N b (n N) (ha N) ω j (p q)+
      oyCoalescingRankedLogCenter N (n N-j) (t+(κ*q)/√(N:ℝ)) = _ at hJ
    have hF : f j (p q) = oyMovingCenteredRankedPath j (n N) N ht ω (κ*q)-
        oyCoalescingRankedLogCenter N (n N-j) (t+(κ*q)/√(N:ℝ)) := by
      rw [show f = oyFixedPinRankedLines N b (n N) (ha N) ω from by unfold f; rw [hL]]
      linarith only [hJ]
    change γ⁻¹*f j (p q)+(-d*τ N/γ)*q+bCenter j =
      (oyMovingCenteredRankedPath j (n N) N ht ω (κ*q)+c)/γ
    rw [hF]
    unfold bCenter oyCoalescingRankedLogCenter d τ
    ring
  have hCon (r v' v'' : ℝ) (hr₀ : r₁ ≤ r) (hr' : r < v') (hr'' : r < v'')
      (hv' : v' ≤ v) (hv'' : v'' ≤ v) :
      (log (oyPartition γ g 0 k r v'')-log (oyPartition γ g 0 k r v'))/γ =
        (log (oyPartition γ g₀ 0 k r v'')-log (oyPartition γ g₀ 0 k r v'))/γ := by
    rw [oyPartition_congr_window γ g g₀ k hr' hr₀ hv' hEq,oyPartition_congr_window γ g g₀ k hr'' hr₀ hv'' hEq]
  have h1 := hCon r₁ w y le_rfl h₁ (h₁.trans_le hwy) (hwy.trans (hyz.trans hzv)) (hyz.trans hzv)
  have h2 := hCon r₂ z v hr (h₂.trans_le hyz) (h₂.trans_le (hyz.trans hzv)) hzv le_rfl
  have h3 := hCon r₁ y z le_rfl (hr.trans_lt h₂) (hr.trans_lt (h₂.trans_le hyz)) (hyz.trans hzv) hzv
  have h4 := hCon r₂ y z hr h₂ (h₂.trans_le hyz) (hyz.trans hzv) hzv
  let H (q : ℝ) := log (oyFixedPinWickTest N b (k+1+l) (a N+p s) (a N+p q) ω)
  let H₀ (q : ℝ) := log (oyFixedPinWickTest N (oyFixedPinWindowBase N t 0) (n N)
    (oyFixedPinWindowClock N 0 (κ*x)) (t+oyFixedPinWindowClock N 0 (κ*q)) ω)
  have hH : H = H₀ := by
    funext q
    unfold H H₀
    rw [hStart,hRead,oyFixedPinWindowBase_zero,hL]
  change ∀ δ : ℝ, 0 < δ →
    (log (oyPartition γ g 0 k r₁ y)-log (oyPartition γ g 0 k r₁ w))/γ ≤ (H y-H w)/γ-δ →
    (H v-H z)/γ ≤ (log (oyPartition γ g 0 k r₂ v)-log (oyPartition γ g 0 k r₂ z))/γ-δ →
    (log (oyPartition γ g 0 k r₁ z)-log (oyPartition γ g 0 k r₁ y))/γ+log (1-exp (-γ*δ))/γ ≤
      (H z-H y)/γ ∧
    (H z-H y)/γ ≤ (log (oyPartition γ g 0 k r₂ z)-log (oyPartition γ g 0 k r₂ y))/γ-log (1-exp (-γ*δ))/γ at hω
  rw [hH,h1,h2,h3,h4] at hω
  exact hω

private def oyNeighborBracketAt (γ : ℝ) (g : ℕ → C(ℝ,ℝ)) (H : ℝ → ℝ) (k : ℕ)
    (r₁ r₂ w y z v δ : ℝ) : Prop :=
  let D (u u' : ℝ) := (H u'-H u)/γ
  let P (r u u' : ℝ) := (log (oyPartition γ g 0 k r u')-log (oyPartition γ g 0 k r u))/γ
  P r₁ w y ≤ D w y-δ → D z v ≤ P r₂ z v-δ →
    P r₁ y z + log (1-exp (-γ*δ))/γ ≤ D y z ∧
    D y z ≤ P r₂ y z-log (1-exp (-γ*δ))/γ

/-- The actual continuum SHE and the continuum ranked curves satisfy the
finite-temperature neighboring bracket on the common physical noise. -/
theorem ae_oyContinuumRankedPath_neighbor_brackets {t κ γ x : ℝ}
    (ht : 0 < t) (hκ : 0 < κ) (hγ : 0 < γ) (hx : 0 < x) (c : ℝ) (k : ℕ)
    {r₁ r₂ w y z v : ℝ} (hr : r₁ ≤ r₂) (h₁ : r₁ < w) (h₂ : r₂ < y)
    (hwy : w ≤ y) (hyz : y ≤ z) (hzv : z ≤ v)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (G : OYGaussianRankedPathVersion t ht) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      let g (j : ℕ) : C(ℝ,ℝ) := ⟨fun u ↦ (G.paths ω j (κ*u)+c)/γ,
        (((G.paths ω j).continuous.comp (continuous_const.mul continuous_id)).add continuous_const).div_const _⟩
      let H (u : ℝ) := log (F.kernel ⟨((κ*x,0),(κ*u,t)),mem_univ _,mem_univ _,ht⟩ ω)
      let D (u u' : ℝ) := (H u'-H u)/γ
      let P (r u u' : ℝ) := (log (oyPartition γ g 0 k r u')-log (oyPartition γ g 0 k r u))/γ
      ∀ δ : ℝ, 0 < δ → P r₁ w y < D w y-δ → D z v < P r₂ z v-δ →
        P r₁ y z + log (1-exp (-γ*δ))/γ ≤ D y z ∧
          D y z ≤ P r₂ y z-log (1-exp (-γ*δ))/γ := by
  let g₀ (ω : NoiseTests → ℝ) (j : ℕ) : C(ℝ,ℝ) := ⟨fun u ↦ (G.paths ω j (κ*u)+c)/γ,
    (((G.paths ω j).continuous.comp (continuous_const.mul continuous_id)).add continuous_const).div_const _⟩
  let g (N : ℕ) (ω : NoiseTests → ℝ) := oyFixedPinScaledRankedPath N ht κ γ c ω
  let H (N : ℕ) (ω : NoiseTests → ℝ) (u : ℝ) := log (oyFixedPinWickTest N (oyFixedPinWindowBase N t 0)
    (oyFixedPinReferenceCount N t) (oyFixedPinWindowClock N 0 (κ*x)) (t+oyFixedPinWindowClock N 0 (κ*u)) ω)
  let Q (u : ℝ) : SHEEndpointDomain univ := ⟨((κ*x,0),(κ*u,t)),mem_univ _,mem_univ _,ht⟩
  let H₀ (ω : NoiseTests → ℝ) (u : ℝ) := log (F.kernel (Q u) ω)
  let W (N : ℕ) (ω : NoiseTests → ℝ) (u : ℝ) := oyFixedPinWickTest N (oyFixedPinWindowBase N t 0)
    (oyFixedPinReferenceCount N t) (oyFixedPinWindowClock N 0 (κ*x)) (t+oyFixedPinWindowClock N 0 (κ*u)) ω
  let pts : Fin 4 → ℝ := ![w,y,z,v]
  let I := Icc (κ*r₁) (κ*v)
  let inc : C(I,ℝ) := ⟨Subtype.val,continuous_subtypeVal⟩
  let C (N : ℕ) (ω : NoiseTests → ℝ) (j : Fin (k+1)) :=
    (oyMovingCenteredRankedPath j.val (oyFixedPinReferenceCount N t) N ht ω).comp inc
  let C₀ (ω : NoiseTests → ℝ) (j : Fin (k+1)) := (G.paths ω j.val).comp inc
  have hJ : TendstoInMeasure whiteNoiseLaw (fun N ω ↦ ((fun i ↦ W N ω (pts i)),C N ω)) atTop
      (fun ω ↦ ((fun i ↦ F.kernel (Q (pts i)) ω),C₀ ω)) :=
    tendstoInMeasure_oyFixedPinSheetAndRankedPaths_finite (Fin.val : Fin (k+1) → ℕ)
      (fun _ ↦ κ*x) (fun i ↦ κ*pts i) (fun _ ↦ (mul_pos hκ hx).le) ht F G (κ*r₁) (κ*v)
  obtain ⟨σ,hσ,hLim⟩ := hJ.exists_seq_tendsto_ae
  have hFin : ∀ᶠ N in atTop, ∀ᵐ ω ∂whiteNoiseLaw, ∀ δ : ℝ, 0 < δ →
      oyNeighborBracketAt γ (g N ω) (H N ω) k r₁ r₂ w y z v δ :=
    eventually_ae_oyFixedPinScaledRankedPath_neighbor_brackets ht hκ hγ hx c k hr h₁ h₂ hwy hyz hzv
  obtain ⟨K,hK⟩ := eventually_atTop.mp hFin
  have hAll : ∀ᵐ ω ∂whiteNoiseLaw, ∀ N : {N : ℕ // K ≤ N}, ∀ δ : ℝ, 0 < δ →
      oyNeighborBracketAt γ (g N ω) (H N ω) k r₁ r₂ w y z v δ := ae_all_iff.mpr fun N ↦ hK N N.property
  have hrv : κ*r₁ ≤ κ*v := mul_le_mul_of_nonneg_left (h₁.le.trans (hwy.trans (hyz.trans hzv))) hκ.le
  let clip : C(ℝ,I) := ⟨fun x ↦ ⟨max (κ*r₁) (min (κ*v) (κ*x)),⟨le_max_left _ _,
    max_le hrv (min_le_left _ _)⟩⟩,(continuous_const.max (continuous_const.min
      (continuous_const.mul continuous_id))).subtype_mk _⟩
  have hClip {q : ℝ} (hq : q ∈ Icc r₁ v) : (clip q:ℝ) = κ*q := by
    change max (κ*r₁) (min (κ*v) (κ*q)) = _
    rw [min_eq_right (mul_le_mul_of_nonneg_left hq.2 hκ.le),max_eq_right (mul_le_mul_of_nonneg_left hq.1 hκ.le)]
  let ch (e : Fin (k+1) → C(I,ℝ)) (j : ℕ) : C(ℝ,ℝ) :=
    if hj : j < k+1 then γ⁻¹ • ((e ⟨j,hj⟩).comp clip+ContinuousMap.const ℝ c) else 0
  have hc : Continuous ch := by
    apply continuous_pi
    intro j
    by_cases hj : j < k+1
    · simp only [ch,dite_eq_left hj]
      have hEval : Continuous (fun e : Fin (k+1) → C(I,ℝ) ↦ e ⟨j,hj⟩) := continuous_apply _
      exact ((((ContinuousMap.continuous_precomp clip).comp hEval).add continuous_const).const_smul γ⁻¹)
    · simpa only [ch,dite_eq_right hj] using (continuous_const : Continuous (fun _ : Fin (k+1) → C(I,ℝ) ↦
        (0:C(ℝ,ℝ))))
  have hCh (N : ℕ) (ω : NoiseTests → ℝ) (j : ℕ) (hj : j ≤ k) (q : ℝ) (hq : q ∈ Icc r₁ v) :
      ch (C N ω) j q = g N ω j q := by
    simp only [ch,dite_eq_left (Nat.lt_succ_of_le hj),smul_apply,add_apply,
      ContinuousMap.comp_apply,C,inc,ContinuousMap.coe_mk,ContinuousMap.const_apply,hClip, hq,
      g,oyFixedPinScaledRankedPath,smul_eq_mul]
    exact inv_mul_eq_div _ _
  have hCh₀ (ω : NoiseTests → ℝ) (j : ℕ) (hj : j ≤ k) (q : ℝ) (hq : q ∈ Icc r₁ v) :
      ch (C₀ ω) j q = g₀ ω j q := by
    simp only [ch,dite_eq_left (Nat.lt_succ_of_le hj),smul_apply,add_apply,
      ContinuousMap.comp_apply,C₀,inc,ContinuousMap.coe_mk,ContinuousMap.const_apply,hClip, hq, g₀,smul_eq_mul]
    exact inv_mul_eq_div _ _
  filter_upwards [hLim,hAll,F.ae_pos_full] with ω hLim hAll hPos
  have hChart : Tendsto (fun N ↦ ch (C (σ N) ω)) atTop (𝓝 (ch (C₀ ω))) :=
    hc.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hLim)
  have hH (i : Fin 4) : Tendsto (fun N ↦ H (σ N) ω (pts i)) atTop (𝓝 (H₀ ω (pts i))) := by
    have hW := (((continuous_apply i).comp continuous_fst).continuousAt.tendsto.comp hLim)
    exact (Real.continuousAt_log (hPos (Q (pts i))).ne').tendsto.comp hW
  have hP {s u : ℝ} (hs : r₁ ≤ s) (hu : u ≤ v) (hsu : s < u) :
      Tendsto (fun N ↦ log (oyPartition γ (g (σ N) ω) 0 k s u)/γ) atTop
        (𝓝 (log (oyPartition γ (g₀ ω) 0 k s u)/γ)) := by
    have hC : Continuous (fun f : ℕ → C(ℝ,ℝ) ↦ oyPartition γ f 0 k s u) :=
      (continuous_oyPartition 0 k).comp (f := fun f ↦ (γ,f,(s,u))) (by fun_prop)
    have hT := hC.continuousAt.tendsto.comp hChart
    have hE := hT.congr (fun N ↦ oyPartition_congr_window γ _ _ k hsu hs hu (hCh (σ N) ω))
    rw [oyPartition_congr_window γ _ _ k hsu hs hu (hCh₀ ω)] at hE
    exact ((Real.continuousAt_log (oyPartition_pos γ _ 0 k hsu).ne').tendsto.comp hE).div_const γ
  let D (N : ℕ) (s u : ℝ) := (H (σ N) ω u-H (σ N) ω s)/γ
  let D₀ (s u : ℝ) := (H₀ ω u-H₀ ω s)/γ
  let P (N : ℕ) (r s u : ℝ) := (log (oyPartition γ (g (σ N) ω) 0 k r u)-
    log (oyPartition γ (g (σ N) ω) 0 k r s))/γ
  let P₀ (r s u : ℝ) := (log (oyPartition γ (g₀ ω) 0 k r u)-log (oyPartition γ (g₀ ω) 0 k r s))/γ
  have hD (i j : Fin 4) : Tendsto (fun N ↦ D N (pts i) (pts j)) atTop (𝓝 (D₀ (pts i) (pts j))) :=
    ((hH j).sub (hH i)).div_const γ
  have hPS {r s u : ℝ} (hr₀ : r₁ ≤ r) (hs : r < s) (hu : r < u) (hs' : s ≤ v) (hu' : u ≤ v) :
      Tendsto (fun N ↦ P N r s u) atTop (𝓝 (P₀ r s u)) := by
    simpa only [P,P₀,sub_div] using (hP hr₀ hu' hu).sub (hP hr₀ hs' hs)
  have hDw : Tendsto (fun N ↦ D N w y) atTop (𝓝 (D₀ w y)) := hD 0 1
  have hDv : Tendsto (fun N ↦ D N z v) atTop (𝓝 (D₀ z v)) := hD 2 3
  have hDz : Tendsto (fun N ↦ D N y z) atTop (𝓝 (D₀ y z)) := hD 1 2
  have hPw := hPS le_rfl h₁ (h₁.trans_le hwy) (hwy.trans (hyz.trans hzv)) (hyz.trans hzv)
  have hPv := hPS hr (h₂.trans_le hyz) (h₂.trans_le (hyz.trans hzv)) hzv le_rfl
  have hP₁ := hPS le_rfl (hr.trans_lt h₂) (hr.trans_lt (h₂.trans_le hyz)) (hyz.trans hzv) hzv
  have hP₂ := hPS hr h₂ (h₂.trans_le hyz) (hyz.trans hzv) hzv
  change ∀ δ : ℝ, 0 < δ → P₀ r₁ w y < D₀ w y-δ → D₀ z v < P₀ r₂ z v-δ → _
  intro δ hδ hleft hright
  let e := log (1-exp (-γ*δ))/γ
  have hl : ∀ᶠ N in atTop, P N r₁ w y ≤ D N w y-δ := by
    have h := (hDw.sub_const δ).sub hPw
    filter_upwards [h.eventually_const_lt (sub_pos.mpr hleft)] with N hN
    exact sub_nonneg.mp hN.le
  have hu : ∀ᶠ N in atTop, D N z v ≤ P N r₂ z v-δ := by
    have h := (hPv.sub_const δ).sub hDv
    filter_upwards [h.eventually_const_lt (sub_pos.mpr hright)] with N hN
    exact sub_nonneg.mp hN.le
  have hb : ∀ᶠ N in atTop, P N r₁ y z+e ≤ D N y z ∧ D N y z ≤ P N r₂ y z-e := by
    filter_upwards [hσ.tendsto_atTop.eventually (eventually_ge_atTop K),hl,hu] with N hN hl hu
    exact hAll ⟨σ N,hN⟩ δ hδ hl hu
  exact ⟨le_of_tendsto_of_tendsto (hP₁.add_const e) hDz (hb.mono fun _ h ↦ h.1),
    le_of_tendsto_of_tendsto hDz (hP₂.sub_const e) (hb.mono fun _ h ↦ h.2)⟩

end HalfSpaceKPZ.Polymer
