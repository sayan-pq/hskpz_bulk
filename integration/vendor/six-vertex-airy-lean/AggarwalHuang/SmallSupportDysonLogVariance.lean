import AggarwalHuang.SmallSupportDysonBulkCentralVariance
import AggarwalHuang.SmallSupportDysonNearEdgeCentralVariance
import AggarwalHuang.SmallSupportDysonEdgeGeometry
import AggarwalHuang.SmallSupportDysonVarianceBudget

/-!
# Uniform logarithmic-square variance for the actual small-source Dyson law
-/

namespace AggarwalHuang

open Set Complex MeasureTheory
open SixVertexJams.Dyson

noncomputable section

set_option maxHeartbeats 2000000

def smallSupportVarianceBulkDepth : ℝ := 1/3072

def smallSupportVarianceOuterConstant : ℝ := 3000000000+(60:ℝ)^(3/2:ℝ)

def smallSupportVarianceBulkConstant : ℝ :=
  32*(bulkDysonKernelConstant (Real.sqrt (smallSupportVarianceBulkDepth/60)))^2+
    7200*(separatedDysonKernelConstant (smallSupportVarianceBulkDepth/3840))^2+
    24*smallSupportVarianceOuterConstant

def smallSupportVarianceNearConstant : ℝ :=
  8000000000000000000000000+144000000000000000000000+
    7200*(separatedDysonKernelConstant smallSupportVarianceBulkDepth)^2+
    24*smallSupportVarianceOuterConstant

def smallSupportVarianceConstant : ℝ := max smallSupportVarianceBulkConstant
  (max smallSupportVarianceNearConstant (4*smallSupportVarianceOuterConstant))

theorem smallSupportVarianceOuterConstant_pos : 0<smallSupportVarianceOuterConstant := by
  unfold smallSupportVarianceOuterConstant
  positivity

theorem smallSupportVarianceConstant_pos : 0<smallSupportVarianceConstant := by
  have h : 4*smallSupportVarianceOuterConstant ≤ smallSupportVarianceConstant :=
    (le_max_right _ _).trans (le_max_right _ _)
  exact (mul_pos (by norm_num) smallSupportVarianceOuterConstant_pos).trans_le h

theorem SmallSupportDysonEdgeGeometry.width_lower {m : ℕ} {x : Fin (m+1) → ℝ}
    {El Er : ℝ} (h : SmallSupportDysonEdgeGeometry x El Er) (hx : ∀ i,|x i| ≤ (1/100:ℝ)) :
    (39/10:ℝ) ≤ Er-El := by
  obtain ⟨a,ha,hMA,hEl⟩ := h.left_root
  obtain ⟨b,hb,hMB,hEr⟩ := h.right_root
  simpa only [hEl,hEr] using smallSupport_dysonEdge_width_lower hx ha hb hMA hMB

theorem smallSupport_dysonCountVariance_logSquare_of_scales {m : ℕ}
    {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i| ≤ (1/100:ℝ)) (hxStrict : StrictMono x)
    {El Er : ℝ} (hGeo : SmallSupportDysonEdgeGeometry x El Er)
    (hm : 2 ≤ m+1)
    (hCut : 30*(criticalCount m)^(-(2/3:ℝ)) ≤ smallSupportVarianceBulkDepth/2)
    (hSmall : 60*(criticalCount m)^(-(2/3:ℝ))<(1/768:ℝ)) (s : ℝ) :
    deformedDysonCountVariance (criticalCount m)⁻¹ x s≤
      smallSupportVarianceConstant*(Real.log (criticalCount m))^2 := by
  let N := criticalCount m
  let η := smallSupportVarianceBulkDepth
  let δ := 30*N^(-(2/3:ℝ))
  let ε := N^(-(1/3:ℝ))
  let cap := smallSupportVarianceOuterConstant
  let L := Real.log N
  have hN : 2 ≤ N := by unfold N criticalCount; exact_mod_cast hm
  have hNP : 0<N := by linarith only [hN]
  have hη : 0<η := by norm_num [η,smallSupportVarianceBulkDepth]
  have hηHi : η<1 := by norm_num [η,smallSupportVarianceBulkDepth]
  obtain ⟨hNCube,hESq,hδ⟩ := smallSupport_variance_microscopic_scales hNP
  change N*ε^3=1 at hNCube
  change 60*ε^2=2*δ at hESq
  change 0<δ at hδ
  have hε : 0<ε := Real.rpow_pos_of_pos hNP _
  change δ≤η/2 at hCut
  have hδOne : δ ≤ 1 := by linarith only [hCut,hηHi]
  have hLogLower := smallSupport_variance_log_count_lower hN
  change (1/2:ℝ) ≤ L at hLogLower
  have hLSq : (1/4:ℝ) ≤ L^2 := by nlinarith only [hLogLower,sq_nonneg (L-1/2)]
  obtain ⟨hLogCutNonneg,hLogCut⟩ := smallSupport_variance_full_cutoff_log_bounds hN hδOne
  change 0 ≤ Real.log (6/δ) at hLogCutNonneg
  change Real.log (6/δ) ≤ L at hLogCut
  have hLogCutSq : Real.log (6/δ)^2 ≤ L^2 := pow_le_pow_left₀ hLogCutNonneg hLogCut 2
  have hCap : 0<cap := smallSupportVarianceOuterConstant_pos
  obtain ⟨hOuterRight,hOuterLeft⟩ := smallSupport_dysonExpandedOuter_variance_caps
    (by omega : 1 ≤ m) hxStrict hx hGeo.left_root hGeo.right_root hSmall
  change (∀ q,Er-2*δ ≤ q → deformedDysonCountVariance N⁻¹ x q ≤ cap) at hOuterRight
  change (∀ q,q ≤ El+2*δ → deformedDysonCountVariance N⁻¹ x q ≤ cap) at hOuterLeft
  have hUpper : deformedDysonCountVariance N⁻¹ x (Er-δ) ≤ cap := hOuterRight _ (by linarith only [hδ])
  have hLower : deformedDysonCountVariance N⁻¹ x (El+δ) ≤ cap := hOuterLeft _ (by linarith only [hδ])
  have hCapLog : 6*cap ≤ 24*cap*L^2 := by
    have h := mul_le_mul_of_nonneg_left hLSq (show 0 ≤ 24*cap by positivity)
    nlinarith only [h]
  have hNear (z : Fin (m+1) → ℝ) (hz : ∀ i,|z i| ≤ (1/100:ℝ)) (hzStrict : StrictMono z)
      {a b q : ℝ} (hZGeo : SmallSupportDysonEdgeGeometry z a b)
      (hZUpper : deformedDysonCountVariance N⁻¹ z (b-δ) ≤ cap)
      (hZLower : deformedDysonCountVariance N⁻¹ z (a+δ) ≤ cap)
      (hInner : 2*δ ≤ b-q) (hClose : b-q≤η) :
      deformedDysonCountVariance N⁻¹ z q ≤ smallSupportVarianceNearConstant*L^2 := by
    have hd : 0<b-q := by linarith only [hInner,hδ]
    have hBand : 2*(b-q) ≤ 2*η := by linarith only [hClose]
    have hBandSmall : 2*η<(1/768:ℝ) := by norm_num [η,smallSupportVarianceBulkDepth]
    have hBandOne : 2*η ≤ 1 := by norm_num [η,smallSupportVarianceBulkDepth]
    have hWidth := hZGeo.width_lower hz
    have hLeftCut : a+δ ≤ b-2*η := by
      dsimp only [η,smallSupportVarianceBulkDepth] at hCut ⊢
      linarith only [hWidth,hCut]
    have hV := smallSupport_dysonCountVariance_nearEdge_le_of_extreme_caps hz hzStrict hm hδ
      (show δ ≤ (b-q)/2 by linarith only [hInner]) hBand hBandSmall hLeftCut hZGeo.width hε
      hNCube.ge (by rw [hESq]; exact hInner) hZGeo.saddle hZGeo.right_root hZUpper hZLower
    obtain ⟨hdLogs,hDLogs,hLocalLogs⟩ := smallSupport_variance_cutoff_log_bounds hN
      (show 30*N^(-(2/3:ℝ)) ≤ (b-q)/2 by linarith only [hInner]) hBand hBandOne
    have hProdLog : Real.log ((b-q)/δ)*Real.log ((2*η)/(b-q)) ≤ L^2 := by
      exact (mul_le_mul hdLogs.2 hDLogs.2 hDLogs.1 (by linarith only [hLogLower])).trans_eq (by ring)
    have hLocal : Real.log (1+N*((b-q)/2)) ≤ 4*L^2 := by
      simpa only [mul_div_assoc] using hLocalLogs.2
    have h₁ := mul_le_mul_of_nonneg_left hLocal (by norm_num : (0:ℝ) ≤ 1000000000000000000000000)
    have h₂ := mul_le_mul_of_nonneg_left hProdLog (by norm_num : (0:ℝ) ≤ 72000000000000000000000)
    have h₃ := mul_le_mul_of_nonneg_left hLogCutSq
      (show 0 ≤ 3600*(separatedDysonKernelConstant η)^2 by positivity)
    have hHalf : 2*η/2=η := by ring
    rw [hHalf] at hV
    change deformedDysonCountVariance N⁻¹ z q≤_ at hV
    unfold smallSupportVarianceNearConstant
    change deformedDysonCountVariance N⁻¹ z q≤
      (8000000000000000000000000+144000000000000000000000+
        7200*(separatedDysonKernelConstant η)^2+24*cap)*L^2
    nlinarith only [hV,h₁,h₂,h₃,hCapLog]
  have hFinal {f B : ℝ} (hB : B ≤ smallSupportVarianceConstant) (h : f ≤ B*L^2) :
      f ≤ smallSupportVarianceConstant*L^2 := h.trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
  by_cases hOutL : s ≤ El+2*δ
  · apply hFinal ((le_max_right _ _).trans (le_max_right _ _))
    have h := hOuterLeft s hOutL
    have hScale := mul_le_mul_of_nonneg_left hLSq (show 0 ≤ 4*cap by positivity)
    change deformedDysonCountVariance N⁻¹ x s ≤ 4*cap*L^2
    nlinarith only [h,hScale]
  by_cases hOutR : Er-2*δ ≤ s
  · apply hFinal ((le_max_right _ _).trans (le_max_right _ _))
    have h := hOuterRight s hOutR
    have hScale := mul_le_mul_of_nonneg_left hLSq (show 0 ≤ 4*cap by positivity)
    change deformedDysonCountVariance N⁻¹ x s ≤ 4*cap*L^2
    nlinarith only [h,hScale]
  have hInnerL : 2*δ ≤ s-El := by linarith only [not_le.mp hOutL]
  have hInnerR : 2*δ ≤ Er-s := by linarith only [not_le.mp hOutR]
  by_cases hBulk : η ≤ min (s-El) (Er-s)
  · have hV := smallSupport_dysonCountVariance_bulk_le_of_extreme_caps hx hxStrict hm hη hBulk hδ hCut
      hGeo.width hGeo.saddle hUpper hLower
    have hLocalLogs := smallSupport_variance_local_log_le_logSquare hN
      (show 0 ≤ 2*(η/3840) by positivity) (show 2*(η/3840) ≤ 1 by norm_num [η,smallSupportVarianceBulkDepth])
    have hLocal : Real.log (1+N*(η/3840)) ≤ 4*L^2 := by
      have hArg : 1+N*(2*(η/3840))/2=1+N*(η/3840) := by ring
      rw [hArg] at hLocalLogs
      exact hLocalLogs.2
    have h₁ := mul_le_mul_of_nonneg_left hLocal
      (show 0 ≤ 4*(bulkDysonKernelConstant (Real.sqrt (η/60)))^2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hLogCutSq
      (show 0 ≤ 3600*(separatedDysonKernelConstant (η/3840))^2 by positivity)
    apply hFinal (le_max_left _ _)
    dsimp only at hV
    unfold smallSupportVarianceBulkConstant
    change deformedDysonCountVariance N⁻¹ x s≤
      (32*(bulkDysonKernelConstant (Real.sqrt (η/60)))^2+
        7200*(separatedDysonKernelConstant (η/3840))^2+24*cap)*L^2
    nlinarith only [hV,h₁,h₂,hCapLog]
  by_cases hNearR : Er-s≤η
  · exact hFinal ((le_max_left _ _).trans (le_max_right _ _)) (hNear x hx hxStrict hGeo hUpper hLower hInnerR hNearR)
  have hNearL : s-El≤η := by
    by_contra h
    exact hBulk (le_min (le_of_not_ge h) (le_of_not_ge hNearR))
  have hRefUpper : deformedDysonCountVariance N⁻¹ (reflectDysonSource x) (-El-δ) ≤ cap := by
    rw [deformedDysonCountVariance_reflectDysonSource hm (inv_pos.mpr hNP) (⟨x,hxStrict⟩ : strictChamber (m+1))]
    have hArg : -(-El-δ)=El+δ := by ring
    rw [hArg]
    exact hLower
  have hRefLower : deformedDysonCountVariance N⁻¹ (reflectDysonSource x) (-Er+δ) ≤ cap := by
    rw [deformedDysonCountVariance_reflectDysonSource hm (inv_pos.mpr hNP) (⟨x,hxStrict⟩ : strictChamber (m+1))]
    have hArg : -(-Er+δ)=Er-δ := by ring
    rw [hArg]
    exact hUpper
  have hRef := hNear (reflectDysonSource x) (abs_reflectDysonSource_le hx)
    (strictMono_reflectDysonSource hxStrict) hGeo.reflect hRefUpper hRefLower
    (q:= -s) (by linarith only [hInnerL]) (by linarith only [hNearL])
  rw [deformedDysonCountVariance_reflectDysonSource hm (inv_pos.mpr hNP) (⟨x,hxStrict⟩ : strictChamber (m+1)),neg_neg] at hRef
  exact hFinal ((le_max_left _ _).trans (le_max_right _ _)) hRef

theorem exists_smallSupport_dysonCountVariance_logSquare_bound :
    ∃ (K : ℕ) (C : ℝ),2 ≤ K ∧ 0<C ∧ ∀ (m : ℕ),K ≤ m+1 →
      ∀ {x : Fin (m+1) → ℝ},StrictMono x → (∀ i,|x i| ≤ (1/100:ℝ)) →
      ∀ s : ℝ,deformedDysonCountVariance (criticalCount m)⁻¹ x s ≤ C*(Real.log (criticalCount m))^2 := by
  obtain ⟨K,hK,hScales⟩ := exists_smallSupport_variance_scale_cutoff
    (show 0<smallSupportVarianceBulkDepth by norm_num [smallSupportVarianceBulkDepth])
  refine ⟨K,smallSupportVarianceConstant,hK,smallSupportVarianceConstant_pos,?_⟩
  intro m hm x hxStrict hx s
  obtain ⟨El,Er,hGeo⟩ := exists_smallSupportDysonEdgeGeometry x hx
  obtain ⟨hCut,hSmall⟩ := hScales (m+1) hm
  apply smallSupport_dysonCountVariance_logSquare_of_scales hx hxStrict hGeo (hK.trans hm)
  · simpa only [criticalCount,Nat.cast_add,Nat.cast_one] using hCut
  · simpa only [criticalCount,Nat.cast_add,Nat.cast_one] using hSmall

end
end AggarwalHuang
