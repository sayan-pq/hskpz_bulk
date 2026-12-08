import AggarwalHuang.SmallSupportDysonCountMeanBound
import AggarwalHuang.NearEdgeSaddleWitness
import AggarwalHuang.DeformedDysonVarianceMeanBound
import AggarwalHuang.ContinuousDensityTail
import AggarwalHuang.SmallSupportDysonFreeConvolution
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Count and variance caps at a microscopic upper-edge cutoff

The actual upper-edge density bound controls the free-convolution mass.
The proved contour error then controls the true count mean. Real-rooted
count compression bounds the count variance by this mean.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open scoped Interval Topology

noncomputable section

theorem smallSupport_dysonRightRoot_unique {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i,|x i| ≤ (1/100:ℝ)) {b c : ℝ}
    (hb : (99/100:ℝ) ≤ b) (hc : (99/100:ℝ) ≤ c)
    (hMass : dysonHeightMass x b 0=dysonHeightMass x c 0) : b=c := by
  apply (strictAntiOn_finiteDysonReciprocalMoment x (k := 2) (by decide)).injOn
    (fun i => by linarith only [(abs_le.mp (hx i)).2,hb])
    (fun i => by linarith only [(abs_le.mp (hx i)).2,hc])
  simpa only [dysonHeightMass_zero] using hMass

/-- Every right zero-height root supplies the same positive near-edge
saddles. The formulation can be used with independently constructed
global support endpoints. -/
theorem smallSupport_nearEdgeSaddleAt_of_rightRoot {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i,|x i| ≤ (1/100:ℝ)) {b y : ℝ}
    (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ))
    (hMass : dysonHeightMass x b 0=criticalCount m)
    (hy : y ∈ Ioo (dysonGraphEdge (criticalCount m)⁻¹ x b 0-1/768)
      (dysonGraphEdge (criticalCount m)⁻¹ x b 0)) :
    HasNearEdgeDysonSaddleAt x (dysonGraphEdge (criticalCount m)⁻¹ x b 0) y := by
  obtain ⟨a,c,v,ha,hc,hInside,_,hMC,hv,_,hZero,hMid⟩ := exists_smallSupport_dysonHeightGraph x hx
  have hC : dysonHeightMass x c 0=criticalCount m := (dysonHeightMass_zero x c).trans hMC
  have hEq : b=c := smallSupport_dysonRightRoot_unique hx hb.1 hc.1 (hMass.trans hC.symm)
  subst b
  exact hasNearEdgeDysonSaddleAt_of_graph_edge_depth hx ha.2 hc hInside hv hZero hMid hC hy

/-- The actual free convolution has at most the square root of the
edge depth as density throughout the microscopic right-edge band. -/
theorem smallSupport_semicircleDensity_le_sqrt_edgeDepth {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i,|x i| ≤ (1/100:ℝ)) {b : ℝ}
    (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ))
    (hMass : dysonHeightMass x b 0=criticalCount m) :
    let N := criticalCount m
    let hτ := mul_pos (inv_pos.mpr (criticalCount_pos m)) (criticalCount_pos m)
    let ρ := semicircleConvolutionDensity (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) hτ
    let E := dysonGraphEdge N⁻¹ x b 0
    (∀ y ≥ E,ρ y=0) ∧ ∀ y ∈ Ioc (E-1/768) E,ρ y ≤ Real.sqrt (E-y) := by
  intro N hτ ρ E
  have hN : 0 < N := criticalCount_pos m
  have ht : 0 < N⁻¹ := inv_pos.mpr hN
  have hAbove (y : ℝ) (hy : E ≤ y) : ρ y=0 :=
    semicircleConvolutionDensity_eq_zero_above_dysonEdge x ht
      (fun i => by linarith only [(abs_le.mp (hx i)).2,hb.1])
      (by simpa only [N,inv_inv] using hMass) hy
  refine ⟨hAbove,?_⟩
  intro y hy
  rcases hy.2.eq_or_lt with hEq | hLt
  · rw [hEq,hAbove E le_rfl,sub_self,Real.sqrt_zero]
  obtain ⟨u,v,hu,hv,hvSmall,hM,hY,hLower,hUpper⟩ :=
    smallSupport_nearEdgeSaddleAt_of_rightRoot hx hb hMass ⟨hy.1,hLt⟩
  have hρ := semicircleConvolutionDensity_at_dysonGraphEdge x ht hv.le
    (fun i => add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv))
    (by simpa only [N,inv_inv] using hM)
  change ρ (dysonGraphEdge N⁻¹ x u v)=v/(N⁻¹*N*Real.pi) at hρ
  rw [inv_mul_cancel₀ hN.ne',one_mul,hY] at hρ
  rw [hρ]
  have hDepth : 0 ≤ E-y := sub_nonneg.mpr hy.2
  have hRoot := Real.sq_sqrt hDepth
  have hV : v ≤ 2*Real.sqrt (E-y) := by
    nlinarith only [hUpper,hRoot,Real.sqrt_nonneg (E-y),hv]
  apply (div_le_iff₀ Real.pi_pos).mpr
  have hPi := mul_nonneg (Real.sqrt_nonneg (E-y)) (show 0 ≤ Real.pi-2 by linarith only [Real.pi_gt_three])
  nlinarith only [hV,hPi]

/-- The actual free-convolution upper tail at depth δ is at most
δ^(3/2), uniformly over all sufficiently small deterministic sources. -/
theorem smallSupport_freeConvolution_tail_edgeCutoff_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i,|x i| ≤ (1/100:ℝ)) {b δ : ℝ}
    (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ))
    (hMass : dysonHeightMass x b 0=criticalCount m) (hδ : 0 < δ) (hδSmall : δ < 1/768) :
    let hτ := mul_pos (inv_pos.mpr (criticalCount_pos m)) (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) hτ
    ν.real (Ioi (dysonGraphEdge (criticalCount m)⁻¹ x b 0-δ)) ≤ δ^(3/2:ℝ) := by
  intro hτ ν
  let ρ := semicircleConvolutionDensity (dysonEmpiricalLaw x : Measure ℝ)
    (dysonEmpiricalLaw_ne_zero x) hτ
  let E := dysonGraphEdge (criticalCount m)⁻¹ x b 0
  obtain ⟨hAbove,hBound⟩ := smallSupport_semicircleDensity_le_sqrt_edgeDepth hx hb hMass
  change (∀ y ≥ E,ρ y=0) at hAbove
  change (∀ y ∈ Ioc (E-1/768) E,ρ y ≤ Real.sqrt (E-y)) at hBound
  have hTail := semicircleFreeConvolutionMeasure_tail_eq_density_integral
    (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x) hτ
    (ae_bound_dysonEmpiricalLaw hx) (show E-δ ≤ E by linarith only [hδ]) hAbove
  change ν.real (Ioi (E-δ))=∫ y in E-δ..E,ρ y at hTail
  rw [hTail]
  have hρ : Continuous ρ := continuous_semicircleConvolutionDensity _ _ _
  have hIntegral := intervalIntegral.integral_mono_on (μ := volume) (show E-δ ≤ E by linarith only [hδ])
    (hρ.intervalIntegrable _ _) (intervalIntegrable_const (c := Real.sqrt δ))
    (fun y hy => (hBound y ⟨by linarith only [hy.1,hδSmall],hy.2⟩).trans
      (Real.sqrt_le_sqrt (by linarith only [hy.1])))
  rw [intervalIntegral.integral_const] at hIntegral
  change _ ≤ δ^(3/2:ℝ)
  have hPower : δ*Real.sqrt δ=δ^(3/2:ℝ) := by
    calc
      _ = δ^(1:ℝ)*δ^(1/2:ℝ) := by rw [Real.rpow_one,Real.sqrt_eq_rpow]
      _ = δ^((1:ℝ)+1/2) := (Real.rpow_add hδ _ _).symm
      _ = _ := by norm_num
  exact hIntegral.trans_eq (by simpa only [smul_eq_mul,sub_sub_cancel] using hPower)

/-- At a cutoff above the microscopic saddle scale, the true count
mean has an absolute contour-error allowance and the expected edge mass. -/
theorem smallSupport_dysonCountMean_edgeCutoff_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hxStrict : StrictMono x) (hx : ∀ i,|x i| ≤ (1/100:ℝ)) {b δ : ℝ}
    (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ))
    (hMass : dysonHeightMass x b 0=criticalCount m) (hδ : 0 < δ) (hδSmall : δ < 1/768)
    (hMicroscopic : 1 ≤ criticalCount m*(δ/30)^(3/2:ℝ)) :
    deformedDysonCountMean (criticalCount m)⁻¹ x (dysonGraphEdge (criticalCount m)⁻¹ x b 0-δ) ≤
      3000000000+criticalCount m*δ^(3/2:ℝ) := by
  let N := criticalCount m
  let E := dysonGraphEdge N⁻¹ x b 0
  have hN : 0 < N := criticalCount_pos m
  obtain ⟨u,v,hu,hv,hvSmall,hM,hY,hLower,_hUpper⟩ :=
    smallSupport_nearEdgeSaddleAt_of_rightRoot hx hb hMass
      (show E-δ ∈ Ioo (E-1/768) E by constructor <;> linarith only [hδ,hδSmall])
  have hLower' : δ/30 ≤ v^2 := by simpa only [E,N,sub_sub_cancel] using hLower
  have hPower : (δ/30)^(3/2:ℝ) ≤ v^3 := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ δ/30) hLower' (by norm_num : (0:ℝ) ≤ 3/2)
    have hVCube : (v^2)^(3/2:ℝ)=v^3 := by
      calc
        _ = (v^(2:ℝ))^(3/2:ℝ) := by rw [Real.rpow_two]
        _ = v^((2:ℝ)*(3/2)) := (Real.rpow_mul hv.le _ _).symm
        _ = _ := by norm_num [Real.rpow_natCast]
    rwa [hVCube] at h
  have hNv : 1 ≤ N*v^3 := hMicroscopic.trans (mul_le_mul_of_nonneg_left hPower hN.le)
  have hMean := abs_smallSupport_dysonCountMean_sub_freeMass_le hxStrict hx hu hv hvSmall hM hNv
  dsimp only at hMean
  rw [hY] at hMean
  have hTail := smallSupport_freeConvolution_tail_edgeCutoff_le hx hb hMass hδ hδSmall
  dsimp only at hTail
  have hTailN := mul_le_mul_of_nonneg_left hTail hN.le
  have hUpper := (abs_le.mp hMean).2
  linarith only [hUpper,hTailN]

/-- The actual count variance at the same microscopic cutoff is
bounded by the proved true count-mean estimate. -/
theorem smallSupport_dysonCountVariance_edgeCutoff_le {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i,|x i| ≤ (1/100:ℝ)) {b δ : ℝ}
    (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ))
    (hMass : dysonHeightMass x b 0=criticalCount m) (hδ : 0 < δ) (hδSmall : δ < 1/768)
    (hMicroscopic : 1 ≤ criticalCount m*(δ/30)^(3/2:ℝ)) :
    deformedDysonCountVariance (criticalCount m)⁻¹ x (dysonGraphEdge (criticalCount m)⁻¹ x b 0-δ) ≤
      3000000000+criticalCount m*δ^(3/2:ℝ) := by
  have hVariance := (deformedDysonCountVariance_le_min_trace (by omega : 2 ≤ m+1)
    (inv_pos.mpr (criticalCount_pos m)) hxStrict
    (dysonGraphEdge (criticalCount m)⁻¹ x b 0-δ)).trans (min_le_left _ _)
  exact hVariance.trans (smallSupport_dysonCountMean_edgeCutoff_le hxStrict hx hb hMass hδ hδSmall hMicroscopic)

/-- The natural cutoff thirty times N^(-2/3) makes both the microscopic
saddle condition and the edge-mass allowance independent of N. -/
theorem microscopic_edgeCutoff_rpow {N : ℝ} (hN : 0 < N) :
    let δ := 30*N^(-(2/3:ℝ))
    0 < δ ∧ N*(δ/30)^(3/2:ℝ)=1 ∧ N*δ^(3/2:ℝ)=(30:ℝ)^(3/2:ℝ) := by
  intro δ
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hPower : (N^(-(2/3:ℝ)))^(3/2:ℝ)=N⁻¹ := by
    rw [← Real.rpow_mul hN.le]
    norm_num [Real.rpow_neg_one]
  refine ⟨hδ,?_,?_⟩
  · dsimp only [δ]
    rw [mul_div_cancel_left₀ _ (by norm_num : (30:ℝ) ≠ 0),hPower,mul_inv_cancel₀ hN.ne']
  · dsimp only [δ]
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 30) (Real.rpow_nonneg hN.le _),hPower]
    field_simp

/-- The actual upper extreme count mean has a fixed finite cap at the
natural microscopic cutoff whenever that cutoff lies in the edge band. -/
theorem smallSupport_dysonCountMean_microscopic_edgeCutoff_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i,|x i| ≤ (1/100:ℝ)) {b : ℝ}
    (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ))
    (hMass : dysonHeightMass x b 0=criticalCount m)
    (hSmall : 30*(criticalCount m)^(-(2/3:ℝ)) < 1/768) :
    deformedDysonCountMean (criticalCount m)⁻¹ x
      (dysonGraphEdge (criticalCount m)⁻¹ x b 0-30*(criticalCount m)^(-(2/3:ℝ))) ≤
      3000000000+(30:ℝ)^(3/2:ℝ) := by
  obtain ⟨hδ,hScale,hMassScale⟩ := microscopic_edgeCutoff_rpow (criticalCount_pos m)
  have h := smallSupport_dysonCountMean_edgeCutoff_le hxStrict hx hb hMass hδ hSmall hScale.ge
  rwa [hMassScale] at h

/-- The actual upper extreme variance has a fixed finite cap at the
natural microscopic cutoff whenever that cutoff lies in the edge band. -/
theorem smallSupport_dysonCountVariance_microscopic_edgeCutoff_le {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i,|x i| ≤ (1/100:ℝ)) {b : ℝ}
    (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ))
    (hMass : dysonHeightMass x b 0=criticalCount m)
    (hSmall : 30*(criticalCount m)^(-(2/3:ℝ)) < 1/768) :
    deformedDysonCountVariance (criticalCount m)⁻¹ x
      (dysonGraphEdge (criticalCount m)⁻¹ x b 0-30*(criticalCount m)^(-(2/3:ℝ))) ≤
      3000000000+(30:ℝ)^(3/2:ℝ) := by
  obtain ⟨hδ,hScale,hMassScale⟩ := microscopic_edgeCutoff_rpow (criticalCount_pos m)
  have h := smallSupport_dysonCountVariance_edgeCutoff_le hm hxStrict hx hb hMass hδ hSmall hScale.ge
  rwa [hMassScale] at h

/-- The microscopic cutoff eventually lies inside the fixed analytic
edge band. The threshold is independent of the deterministic source. -/
theorem eventually_microscopic_edgeCutoff_small :
    ∀ᶠ n : ℕ in atTop,2 ≤ n ∧ 30*(n:ℝ)^(-(2/3:ℝ)) < 1/768 := by
  have hLim : Tendsto (fun n : ℕ => 30*(n:ℝ)^(-(2/3:ℝ))) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero,Function.comp_def] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/3)).comp
        tendsto_natCast_atTop_atTop).const_mul 30)
  exact (eventually_ge_atTop (2:ℕ)).and (hLim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/768)))

/-- The logarithm of the inverse microscopic cutoff costs at most one
logarithm of the particle count. -/
theorem log_microscopic_edgeCutoff_le {N : ℝ} (hN : 1 ≤ N) :
    Real.log (6/(30*N^(-(2/3:ℝ)))) ≤ Real.log N := by
  have hNP : 0 < N := zero_lt_one.trans_le hN
  have hPower : 0 < N^(-(2/3:ℝ)) := Real.rpow_pos_of_pos hNP _
  rw [Real.log_div (by norm_num : (6:ℝ) ≠ 0) (mul_ne_zero (by norm_num) hPower.ne'),
    Real.log_mul (by norm_num : (30:ℝ) ≠ 0) hPower.ne',Real.log_rpow hNP]
  have hLog := Real.log_le_log (by norm_num : (0:ℝ) < 6) (by norm_num : (6:ℝ) ≤ 30)
  have hLogN := Real.log_nonneg hN
  linarith only [hLog,hLogN]

/-- A fixed lower bound on the particle count suffices for the actual
upper extreme variance cap at every admissible small source. -/
theorem exists_smallSupport_dysonRightExtreme_variance_cutoff :
    ∃ (K : ℕ),2 ≤ K ∧ ∀ (m : ℕ),K ≤ m+1 →
      ∀ {x : Fin (m+1) → ℝ},StrictMono x → (∀ i,|x i| ≤ (1/100:ℝ)) →
      ∀ {b : ℝ},b ∈ Icc (99/100:ℝ) (101/100:ℝ) →
      dysonHeightMass x b 0=criticalCount m →
      deformedDysonCountVariance (criticalCount m)⁻¹ x
        (dysonGraphEdge (criticalCount m)⁻¹ x b 0-30*(criticalCount m)^(-(2/3:ℝ))) ≤
        3000000000+(30:ℝ)^(3/2:ℝ) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp eventually_microscopic_edgeCutoff_small
  let K' := max K 2
  refine ⟨K',le_max_right _ _,?_⟩
  intro m hm x hxStrict hx b hb hMass
  have hN := hK (m+1) ((le_max_left _ _).trans hm)
  apply smallSupport_dysonCountVariance_microscopic_edgeCutoff_le (by omega) hxStrict hx hb hMass
  simpa only [criticalCount,Nat.cast_add,Nat.cast_one] using hN.2

end
end AggarwalHuang
