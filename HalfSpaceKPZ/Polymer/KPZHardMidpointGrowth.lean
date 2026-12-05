module

public import HalfSpaceKPZ.Polymer.BrownianBridgeLowWallApproximation
public import HalfSpaceKPZ.Polymer.KPZHardHighRankDescent

/-! # Row-width growth in stationary hard-bridge resampling -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem midpointEvent_le_of_wall_endpoint_le {m : ℕ} {T : ℝ≥0} (hT : 0 < T) {σ : ℝ}
    (hσ : 0 < σ) (p q : BrownianBridgeEndpointPair (m+1)) (hp₀ : StrictAnti p.1) (hp₁ : StrictAnti p.2)
    (hq₀ : StrictAnti q.1) (hq₁ : StrictAnti q.2) (h₀ : p.1 ≤ q.1) (h₁ : p.2 ≤ q.2)
    (lower upper : C(Iic T,ℝ)) (hWall : ∀ u : Iic T, lower u ≤ upper u)
    (hl₀ : lower ⟨0,mem_Iic.mpr zero_le⟩ < p.1 (Fin.last m))
    (hl₁ : lower ⟨T,le_rfl⟩ < p.2 (Fin.last m))
    (hu₀ : upper ⟨0,mem_Iic.mpr zero_le⟩ < q.1 (Fin.last m))
    (hu₁ : upper ⟨T,le_rfl⟩ < q.2 (Fin.last m)) (s : Iic T) {a b : ℝ} (hab : a < b) :
    brownianHardNearestLowerCompactKernel m σ hT (p,lower) {f | b ≤ f 0 s} ≤
      brownianHardNearestLowerCompactKernel m σ hT (q,upper) {f | a ≤ f 0 s} := by
  let μ := brownianHardNearestLowerCompactKernel m σ hT (p,lower)
  let ν := brownianHardNearestLowerCompactKernel m σ hT (q,upper)
  let U := {f : Fin (m+1) → C(Iic T,ℝ) | b ≤ f 0 s}
  let V := {f : Fin (m+1) → C(Iic T,ℝ) | a ≤ f 0 s}
  let φ (x : Unit → ℝ) : ℝ := max 0 (min 1 ((x ()-a)/(b-a)))
  let F (f : Fin (m+1) → C(Iic T,ℝ)) := φ (fun _ ↦ f 0 s)
  have hba : 0 < b-a := sub_pos.mpr hab
  have cφ : Continuous φ := by unfold φ; fun_prop
  have mφ : Monotone φ := by
    intro x y hxy
    exact max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (sub_le_sub_right (hxy ()) _) hba.le))
  have bφ (x : Unit → ℝ) : φ x ∈ Icc 0 1 := ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have mEval : Measurable (fun f : Fin (m+1) → C(Iic T,ℝ) ↦ f 0 s) :=
    (ContinuousMap.measurable_eval s).comp (measurable_pi_apply (0:Fin (m+1)))
  have mF : Measurable F := cφ.measurable.comp (Measurable.of_eval fun _ ↦ mEval)
  have hF₀ (f : Fin (m+1) → C(Iic T,ℝ)) : 0 ≤ F f := bφ (fun _ ↦ f 0 s) |>.1
  have hF₁ (f : Fin (m+1) → C(Iic T,ℝ)) : F f ≤ 1 := bφ (fun _ ↦ f 0 s) |>.2
  have hF (f) : ‖F f‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hF₀ f)]
    exact hF₁ f
  have mU : MeasurableSet U := measurableSet_le measurable_const
    ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply _))
  have mV : MeasurableSet V := measurableSet_le measurable_const
    ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply _))
  have iμ : Integrable F μ := Integrable.of_bound mF.aestronglyMeasurable 1 (ae_of_all _ hF)
  have iν : Integrable F ν := Integrable.of_bound mF.aestronglyMeasurable 1 (ae_of_all _ hF)
  have hμ : μ.real U ≤ ∫ f, F f ∂μ := by
    rw [← integral_indicator_one mU]
    refine integral_mono_of_nonneg (ae_of_all _ fun f ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) f) iμ
      (ae_of_all _ fun f ↦ ?_)
    by_cases hf : f ∈ U
    · rw [indicator_of_mem hf]
      change b ≤ f 0 s at hf
      have hDiv : 1 ≤ (f 0 s-a)/(b-a) := (le_div_iff₀ hba).mpr (by
        simpa only [one_mul,sub_le_sub_iff_right] using hf)
      exact (le_min le_rfl hDiv).trans (le_max_right _ _)
    · rw [indicator_of_notMem hf]; exact hF₀ f
  have hν : (∫ f, F f ∂ν) ≤ ν.real V := by
    rw [← integral_indicator_one mV]
    refine integral_mono_of_nonneg (ae_of_all _ hF₀) (integrable_const 1 |>.indicator mV)
      (ae_of_all _ fun f ↦ ?_)
    by_cases hf : f ∈ V
    · rw [indicator_of_mem hf]; exact hF₁ f
    · rw [indicator_of_notMem hf]
      have hfa : f 0 s < a := lt_of_not_ge hf
      exact max_le le_rfl ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfa.le) hba.le))
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top ν _)).mp
    (hμ.trans ((integral_brownianHardNearestLowerCompactKernel_le_of_wall_endpoint_le m hσ hT
      p q hp₀ hp₁ hq₀ hq₁ h₀ h₁ lower upper hWall hl₀ hl₁ hu₀ hu₁
      (fun _ : Unit ↦ 0) (fun _ ↦ s) φ cφ mφ bφ).trans hν))

/-- The exact hard avoiding bridge with a compatible lower wall and both
bottom pins high has a positive square-root row-width midpoint displacement. -/
theorem hardBridgeTopMidpointGrowth : HardBridgeTopMidpointGrowth := by
  refine ⟨1/4,by norm_num,1/4,by norm_num,by norm_num,?_⟩
  filter_upwards [eventually_brownianOrderedBridgeMidpointLaw_maximum_ge_sqrt_rank] with m hm
  intro T hT p hp₀ hp₁ hWall₀ hWall₁ L hL₀ hL₁
  let σ := √(2:ℝ)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by norm_num)
  have hσone : 1 < σ := by
    have hs : σ^2 = 2 := Real.sq_sqrt (by norm_num)
    by_contra! hh
    nlinarith only [hs, hσ, mul_nonneg hσ.le (sub_nonneg.mpr hh)]
  let b := √((m:ℝ)+1)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  let r := NNReal.sqrt T
  have hr : 0 < r := NNReal.sqrt_pos.mpr hT
  let c : ℝ≥0 := 2/r
  have hc : 0 < c := div_pos (by norm_num) hr
  have hClock : c^2*T = 4 := by
    unfold c r
    rw [div_pow,NNReal.sq_sqrt,div_mul_cancel₀ _ hT.ne']
    norm_num
  let d := L/σ - b/(2*(c:ℝ))
  let s : Iic T := ⟨T/2,(div_lt_self hT (by norm_num)).le⟩
  have hSmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε*(m:ℝ) ≤ b/2 := by
    have hC : Continuous (fun ε : ℝ ↦ ε*(m:ℝ)) := continuous_id.mul continuous_const
    have h := hC.continuousAt (x := (0:ℝ)) |>.tendsto
    have hE := h.eventually (gt_mem_nhds (show (0:ℝ)*(m:ℝ) < b/2 by simpa using half_pos hb))
    exact ((eventually_nhdsWithin_of_eventually_nhds hE).mono fun _ h ↦ h.le)
  obtain ⟨ε,hε,hεSmall,hεPos⟩ := (hm.and (hSmall.and self_mem_nhdsWithin)).exists
  let x := brownianDysonEquallySpacedStart (n := m+1) ε
  have hx : StrictMono x := strictMono_brownianDysonEquallySpacedStart hεPos
  let y (i : Fin (m+1)) := σ*(x i.rev/(c:ℝ)+d)
  let q : BrownianBridgeEndpointPair (m+1) := (y,y)
  have hc' : 0 < (c:ℝ) := hc
  have hy : StrictAnti y := by
    intro i j hij
    exact mul_lt_mul_of_pos_left (add_lt_add_left ((div_lt_div_iff_of_pos_right hc').mpr
      (hx (Fin.rev_lt_rev.mpr hij))) d) hσ
  have hyL (i : Fin (m+1)) : y i ≤ L := by
    have hi : x i.rev ≤ b/2 := (mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.le_of_lt_succ i.rev.isLt))
      hεPos.le).trans hεSmall
    have hi' := (div_le_div_iff_of_pos_right hc').mpr hi
    have he : b/2/(c:ℝ) = b/(2*(c:ℝ)) := div_div _ _ _
    rw [he] at hi'
    have hy' : x i.rev/(c:ℝ)+d ≤ L/σ := by dsimp [d]; linarith
    change σ*(x i.rev/(c:ℝ)+d) ≤ L
    exact (mul_le_mul_of_nonneg_left hy' hσ.le).trans_eq (mul_div_cancel₀ _ hσ.ne')
  let H := σ*(b/(c:ℝ)+d)
  have hHG : (1/4:ℝ≥0∞) < brownianOrderOnlyBridgeFamilyLaw σ hT q {f | H ≤ f 0 s.val} := by
    rw [brownianOrderOnlyBridgeFamilyLaw_midpoint_ge_of_scaled hT hc hClock hσ x hx d b]
    exact hε
  have hAux : c = 2/r := rfl
  have hR : (r:ℝ) = √(T:ℝ) := Real.coe_sqrt
  have hS : √((T:ℝ)*((m:ℝ)+1)) = (r:ℝ)*b := by
    rw [hR]
    exact Real.sqrt_mul (x := (T:ℝ)) T.property ((m:ℝ)+1)
  have hH : L+(1/4)*√((T:ℝ)*((m:ℝ)+1)) < H := by
    rw [hS]
    have hr' : 0 < (r:ℝ) := hr
    have hScale : b/(c:ℝ) = (r:ℝ)*b/2 := by
      rw [hAux,NNReal.coe_div,NNReal.coe_ofNat]
      field_simp
    have hHalf : b/(2*(c:ℝ)) = b/(c:ℝ)/2 := by rw [div_div,mul_comm (c:ℝ)]
    have hHexact : H = L+σ*((r:ℝ)*b)/4 := by
      unfold H d
      rw [hHalf,hScale]
      field_simp [hσ.ne']
      ring
    rw [hHexact]
    have hm := mul_lt_mul_of_pos_right hσone (mul_pos hr' hb)
    nlinarith only [hm]
  let B : BrownianBridgeBandParameters (m+1) 0 0 := (y,y,Fin.elim0,Fin.elim0)
  have hSurv : 0 < brownianBridgeFamilyReferenceKernel σ hT B (brownianBridgeBandEvent T B.2.2.1 B.2.2.2) := by
    apply brownianBridgeFamilyReferenceKernel_band_pos_of_template hσ hT B
      (fun i ↦ ContinuousMap.const _ (y i)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    exact ⟨fun _ _ hij _ _ ↦ hy hij,fun _ j ↦ j.elim0,fun _ j ↦ j.elim0⟩
  have hK : IsCompact (Iic T : Set ℝ≥0) := by
    simpa only [Icc_bot] using (isCompact_Icc (a := (⊥:ℝ≥0)) (b := T))
  let : CompactSpace (Iic T : Set ℝ≥0) := isCompact_iff_compactSpace.mp hK
  obtain ⟨C₀,hC₀⟩ := (isCompact_univ.image p.2.continuous).bddBelow
  let C := min C₀ (y (Fin.last m)-1)
  obtain ⟨D,hD,hProb⟩ := exists_brownianHardNearestLowerCompactKernel_const_floor_midpoint_gt
    hT q s H C (1/4) hHG hSurv
  have hDC : D < y (Fin.last m) :=
    (hD.trans (min_le_right _ _)).trans_lt (sub_lt_self _ (by norm_num))
  have hDWall (u : Iic T) : D ≤ p.2 u := (hD.trans (min_le_left _ _)).trans (hC₀ ⟨u,mem_univ u,rfl⟩)
  exact hProb.le.trans (midpointEvent_le_of_wall_endpoint_le hT hσ q p.1 hy hy hp₀ hp₁
    (fun i ↦ (hyL i).trans (hL₀.trans (hp₀.antitone (Fin.le_last i))))
    (fun i ↦ (hyL i).trans (hL₁.trans (hp₁.antitone (Fin.le_last i))))
    (ContinuousMap.const _ D) p.2 hDWall hDC hDC hWall₀ hWall₁ s hH)

/-- Deep curves in any actual stationary ranked SHE cluster descend at
least on the rank-to-the-two-thirds scale in probability at a fixed point. -/
theorem eventually_measureReal_oyLargeDurationRankedCluster_rank_ge_neg_scale_lt_unconditional
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ))
    {p : ℝ} (hp : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      μ.toMeasure.real {f | -c*((m:ℝ)+1)^(2/3:ℝ) ≤ f m 0} < p :=
  eventually_measureReal_oyLargeDurationRankedCluster_rank_ge_neg_scale_lt F mF τ hτ hScale G hμ
    hardBridgeTopMidpointGrowth hp

end HalfSpaceKPZ.Polymer
